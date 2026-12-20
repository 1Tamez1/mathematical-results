import Channel.Robust

/-! Padding and all boundary regimes not requiring the special
exceptional-set constructions. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k m h M : ℕ} {L ε δ ρ p : ℝ}

def extendZeros (h : ℕ) (x : Vec k) : Vec (k+h) := Fin.addCases x (fun _ => 0)

lemma zeros_cube {x : Vec k} (v : Cube x) : Cube (extendZeros h x) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa [extendZeros] using v i
  | right i => simp [extendZeros]

lemma zeros_within {x y : Vec k} (z : 0 ≤ δ) (a : Within δ x y) :
    Within δ (extendZeros h x) (extendZeros h y) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa [extendZeros] using a i
  | right i => simp [extendZeros,z]

def padded (C : RealCode r k M L) (h : ℕ) (l : 0 ≤ L) : RealCode r (k+h) M L where
  analog x := extendZeros h (C.analog x)
  bounded hx := zeros_cube (C.bounded hx)
  lip v w t f := zeros_within (mul_nonneg l t) (C.lip v w t f)
  digital := C.digital
  decode i z := C.decode i (project k h z)

lemma padded_legal {C : RealCode r k M L} (c : Legal C) (h : ℕ) (l : 0 ≤ L) :
    Legal (padded C h l) := by
  have v : Measurable (project k h) := measurable_pi_lambda _ fun i =>
    measurable_pi_apply (i.castAdd h)
  exact ⟨c.digital,c.decode.comp (measurable_fst.prodMk (v.comp measurable_snd))⟩

lemma padded_good {C : RealCode r k M L} {x : Vec r} (c : C.Good ε δ x)
    (h : ℕ) (l : 0 ≤ L) : (padded C h l).Good ε δ x := by
  intro z hz
  apply c
  intro i
  simpa [padded,extendZeros,project] using hz (i.castAdd h)

lemma AllPoints.pad (c : AllPoints r k L ε δ M) (h : ℕ) (l : 0 ≤ L) :
    AllPoints r (k+h) L ε δ M := by
  obtain ⟨C,b,g⟩ := c
  exact ⟨padded C h l,padded_legal b h l,fun x v => padded_good (g x v) h l⟩

lemma Worst.pad (c : Worst r k L ε δ p M) (h : ℕ) (l : 0 ≤ L) :
    Worst r (k+h) L ε δ p M := by
  intro μ u
  obtain ⟨C,b,E,B,f,g⟩ := c μ u
  exact ⟨padded C h l,padded_legal b h l,E,B,f,fun x v d => padded_good (g x v d) h l⟩

lemma good_no_channel {C : RealCode r 0 M L} {x : Vec r} (c : C.Good ε δ x) (ρ : ℝ) :
    C.Good ε ρ x := fun z _ => c z fun i => Fin.elim0 i

lemma no_channel_all (c : AllPoints r 0 L ε δ M) (ρ : ℝ) : AllPoints r 0 L ε ρ M := by
  obtain ⟨C,b,g⟩ := c
  exact ⟨C,b,fun x v => good_no_channel (g x v) ρ⟩

lemma no_channel_worst (c : Worst r 0 L ε δ p M) (ρ : ℝ) : Worst r 0 L ε ρ p M := by
  intro μ u
  obtain ⟨C,b,E,B,f,g⟩ := c μ u
  exact ⟨C,b,E,B,f,fun x v d => good_no_channel (g x v d) ρ⟩

theorem digital_only (r k : ℕ) (δ : ℝ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) :
    ∃ M, AllPoints r k L ε δ M ∧ (M:ℝ) ≤ 3^r * (1/ε)^r := by
  obtain ⟨A,c,b⟩ := noiseless_project 0 r l u v
  have g := (no_channel_all c δ).pad k (zero_le_one.trans l)
  exact ⟨A,by simpa only [zero_add] using g,by simpa [flatLoss] using b⟩

theorem no_channels (r : ℕ) (δ : ℝ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst r 0 L ε δ p) ((1/ε)^r) (boxLoss r 0) ∧
    Order (AllPoints r 0 L ε δ) ((1/ε)^r) (boxLoss r 0) := by
  have low (M : ℕ) (g : Worst r 0 L ε δ p M) : (1/ε)^r ≤ boxLoss r 0 * M := by
    obtain ⟨A,w⟩ := (no_channel_worst g 1).reliable (meshN 0 L ε 1)
    have t := box_convert u zero_lt_one e (A.volume ⟨l,u,zero_lt_one,le_rfl⟩ w)
    simpa [volumePrice] using t
  obtain ⟨A,c,b⟩ := digital_only r 0 δ l u v
  have w : (A:ℝ) ≤ boxLoss r 0 * (1/ε)^r := by
    rw [boxLoss,add_zero]
    linarith [show 0 ≤ (3:ℝ)^r * (1/ε)^r by positivity]
  exact ⟨⟨low,A,c.worst a,w⟩,fun M q => low M (q.worst a),A,c,w⟩

def identityCode (r : ℕ) (l : 1 ≤ L) : RealCode r r 1 L where
  analog := id
  bounded x := x
  digital _ := 0
  decode _ := id
  lip := by
    intro x y t _ _ p q i
    have e := le_mul_of_one_le_left p l
    exact ⟨(q i).1.trans (add_le_add le_rfl e),(q i).2.trans (add_le_add le_rfl e)⟩

theorem identity_noiseless (b : r ≤ k) (l : 1 ≤ L) (u : 0 ≤ ε) :
    AllPoints r k L ε 0 1 := by
  have g : AllPoints r r L ε 0 1 :=
    ⟨identityCode r l,⟨measurable_const,measurable_snd⟩,
      fun _ _ _ a i => ⟨(a i).1.trans (add_le_add le_rfl u),(a i).2.trans (add_le_add le_rfl u)⟩⟩
  simpa only [Nat.add_sub_of_le b] using g.pad (k-r) (zero_le_one.trans l)

theorem no_input (k : ℕ) (ε δ : ℝ) (l : 1 ≤ L) : AllPoints 0 k L ε δ 1 :=
  no_channel_all (δ:=0) (ε:=ε)
    ⟨identityCode 0 l,⟨measurable_const,measurable_snd⟩,
      fun _ _ _ _ i => Fin.elim0 i⟩ δ |>.pad k (zero_le_one.trans l) |>
        (fun h => by simpa using h)

lemma Worst.one (g : Worst r k L ε δ p M) : (1:ℝ) ≤ M := by
  obtain ⟨C,_⟩ := g _ (uniform_prior r)
  exact code_one C

lemma AllPoints.one (g : AllPoints r k L ε δ M) : (1:ℝ) ≤ M := by
  obtain ⟨C,_⟩ := g
  exact code_one C

end
end Channel
