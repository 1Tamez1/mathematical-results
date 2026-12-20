import Channel.FoldSignal

/-! A Borel decoding table for the expanding construction. Its input
is a finite tag and a vector of integer readings, even for negative noise. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M n : ℕ} {a L δ ε : ℝ} {x y : Vec r}

def candidates (δ : ℝ) (f : Vec r → Vec k) (g : Vec r → Fin M) (p : Fin M)
    (q : Fin k → ℤ) (x : Vec r) :=
  Cube x ∧ g x = p ∧ ∃ z, Within δ (f x) z ∧ reading δ z = q

def chooseTable (δ : ℝ) (f : Vec r → Vec k) (g : Vec r → Fin M) (p : Fin M)
    (q : Fin k → ℤ) : Vec r :=
  if h : ∃ x, candidates δ f g p q x then Classical.choose h else 0

lemma table_all (z : 0 < n) (u : 1 ≤ n*ε) (d : 0 < δ)
    (f : Vec r → Vec k) (g : Vec r → Fin M) (b : Measurable g)
    (v : ∀ {x}, Cube x → Cube (f x))
    (l : ∀ {x y t}, Cube x → Cube y → 0 ≤ t → Within t x y → Within (L*t) (f x) (f y))
    (c : ∀ {x y}, Cube x → Cube y → g x = g y → Similar (4*δ) (f x) (f y) →
      coarse n x = coarse n y) :
    AllPoints r k L ε δ M := by
  let C : RealCode r k M L := {
    analog := f, digital := g, bounded := v, lip := l
    decode := fun p y => chooseTable δ f g p (reading δ y) }
  refine ⟨C,⟨b,table_borel δ (chooseTable δ f g)⟩,fun x hx w hw => ?_⟩
  have t : ∃ y, candidates δ f g (g x) (reading δ w) y := ⟨x,hx,rfl,w,hw,rfl⟩
  obtain ⟨hy,e,w',s,q⟩ := Classical.choose_spec t
  have a := c hx hy e.symm (reading_matches d (by linarith : 3*δ < 4*δ) hw s q.symm)
  simp only [C,chooseTable,dif_pos t]
  exact close_of_coarse hx hy a u z

namespace Fold

variable {h Q b : ℕ}

abbrev Tag (r h n : ℕ) (δ a : ℝ) :=
  (Fin (r+h) → Fin 2) × (Fin r → Fin (period n (δ/a)))

def count (r h n : ℕ) (δ a : ℝ) := 2^(r+h) * period n (δ/a) ^r

def tagEquiv (r h n : ℕ) (δ a : ℝ) : Tag r h n δ a ≃ Fin (count r h n δ a) :=
  Fintype.equivFinOfCardEq (by simp [Tag,count])

def tag (h b Q n : ℕ) (δ a : ℝ) (x : Vec r) : Fin (count r h n δ a) :=
  tagEquiv r h n δ a (bits h b Q a x,fun i =>
    quant (⌊4*(δ/a)*n⌋₊+1) (coarse n x i))

lemma tag_borel (r h b Q n : ℕ) (δ a : ℝ) : Measurable (tag (r:=r) h b Q n δ a) := by
  refine from_signature ((bits_borel r h b Q a).prodMk (coarse_borel n)) ?_
  intro x y he
  have t : bits h b Q a x = bits h b Q a y := congrArg Prod.fst he
  have v : coarse n x = coarse n y := congrArg Prod.snd he
  simp only [tag,t,v]

theorem Plan.all (p : Plan r h b Q a L δ) (z : 0 < n) (u : 1 ≤ n*ε) :
    AllPoints r (r+h) L ε δ (count r h n δ a) := by
  refine table_all z u p.noise (signal h b Q a) (tag h b Q n δ a)
    (tag_borel _ _ _ _ _ _ _) (fun _ => signal_cube _ _ _ _ _)
    (fun _ _ l w => p.signal_lip l w) ?_
  intro x y v w e g
  have q := (tagEquiv r h n δ a).injective e
  have t := p.unfold v w (congrArg Prod.fst q) g
  funext i
  have s : coarse n x i % period n (δ/a) = coarse n y i % period n (δ/a) :=
    congrArg (fun z => (z.2 i).val) q
  exact mod_close s (bin_difference n (v i).1 (t i).1) (bin_difference n (w i).1 (t i).2)

end Fold
end
end Channel
