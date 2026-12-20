import Channel.FullBins

/-! On a saturated separated grid the digital tag and analog box
form a bijection. Every choice in a nonempty overlap would violate
injectivity for a common reading. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

structure Test (f : Digits n r → Vec r) (ε : ℝ) : Prop where
  inside : ∀ i, Cube (f i)
  sep : ∀ i j, Within (2*ε) (f i) (f j) → i = j

variable {f : Digits n r → Vec r}

def Tight (C : RealCode r k M L) (f : Digits n r → Vec r) (δ : ℝ) (m : ℕ) :=
  ∃ g : Digits n r → Digits m k,
    (∀ i, Fits (2*δ) (C.analog (f i)) (g i)) ∧
    (∀ i v, Fits (2*δ) (C.analog (f i)) v → g i = v) ∧ Function.Surjective g

theorem Test.full (t : Test f ε) (a : Entire C ε δ) (d : 0 < δ)
    (b : 1 ≤ (m+1:ℝ)*(2*δ)) (e : (n+1)^r = M*(m+1)^k) : Tight C f δ m := by
  choose g h using fun i => fits_cube (by positivity) b (C.bounded (t.inside i))
  let z (i) := (C.digital (f i),g i)
  have different (i j) (p : C.digital (f i) = C.digital (f j))
      (s : Fits (2*δ) (C.analog (f j)) (g i)) : i = j :=
    t.sep _ _ (pair (a _ (t.inside i)) (a _ (t.inside j)) p ((h i).close s))
  have w : Function.Injective z := by
    intro i j u
    apply different _ _ (congrArg Prod.fst u)
    rw [show g i = g j from congrArg Prod.snd u]
    exact h _
  have y : Function.Surjective z := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨w,by simpa only [Digits,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]⟩).2
  refine ⟨g,h,fun i v u => ?_,fun v => ?_⟩
  · obtain ⟨j,s⟩ := y (C.digital (f i),v)
    have r : g j = v := congrArg Prod.snd s
    have q := different j i (congrArg Prod.fst s) (by rwa [r])
    exact q ▸ r
  obtain ⟨i,u⟩ := y (C.digital (f 0),v)
  exact ⟨i,congrArg Prod.snd u⟩

lemma Tight.outside (p : Tight C f δ m) (q : 0 < m)
    (g : 1 ≤ (m+1:ℝ)*(2*δ)) (h : (m:ℝ)*(2*δ) < 1) (v : Digits n r) (i : Fin k) :
    C.analog (f v) i < 1-2*δ ∨ m*(2*δ) < C.analog (f v) i := by
  obtain ⟨j,b,t,_⟩ := p
  by_contra! e
  obtain ⟨a,u,w,l⟩ := overlap q g h e.1 e.2
  have x := t v _ (adjusted (b v) w)
  have y := t v _ (adjusted (b v) l)
  exact u (by simpa only [Function.update_self] using congrFun (x.symm.trans y) i)

lemma Tight.sides (p : Tight C f δ m) (q : 0 < m) (d : 0 < δ)
    (g : 1 ≤ (m+1:ℝ)*(2*δ)) (h : (m:ℝ)*(2*δ) < 1) (i : Fin k) :
    ∃ x y, C.analog (f x) i < 1-2*δ ∧ m*(2*δ) < C.analog (f y) i := by
  have side := p.outside q g h
  obtain ⟨j,b,_,s⟩ := p
  obtain ⟨x,u⟩ := s (fun _ => 0)
  obtain ⟨y,v⟩ := s (fun _ => Fin.last m)
  have w := (b x i).2
  have z := (b y i).1
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast q
  have t := le_mul_of_one_le_left (show 0 ≤ 2*δ by positivity) a
  rw [u,first (t.trans h.le),zero_add] at w
  rw [v,last g] at z
  exact ⟨x,y,(side x i).resolve_right (w.trans t).not_gt,
    (side y i).resolve_left z.not_gt⟩

end
end Channel.Saturation
