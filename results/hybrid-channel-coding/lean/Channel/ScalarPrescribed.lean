import Channel.ScalarCost

/-! Exact order for one scalar and a prescribed number of uniform
public seeds. The lower bound concerns actual correctness and does
not assume any Borel family of certificates. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d m r M P : ℕ} {ε p δ : ℝ} {ω : ℝ → ℝ}

def Fixed (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (P M : ℕ) :=
  0 < P ∧ ∃ F : Fin P → Code r M ω, Actual F (coins P) ε δ p

lemma certified (g : Family r ω ε δ p M P) : Fixed r ω ε δ p P M := by
  obtain ⟨v,F,E,_,q,h⟩ := g
  refine ⟨v,F,?_⟩
  intro x hx
  rw [coins_real,div_le_iff₀ (by exact_mod_cast v : (0:ℝ) < P)]
  refine le_trans ?_ (h x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have w : ¬ (F i).Good ε δ x := by
    simpa only [mem_filter,mem_univ,true_and,Set.mem_setOf_eq] using hi
  exact by_contra (fun e => w (q i x hx e))

lemma Fixed.lottery (s : Shape ω) (g : Fixed r ω ε δ p P M) : Lottery r ω ε δ p M := by
  obtain ⟨v,F,h⟩ := g
  exact ⟨Fin P,inferInstance,inferInstance,coins P,F,coins_prob v,Joint.finite s F,h⟩

lemma cover (s : Shape ω) (u : 0 < ε) (o : 0 ≤ δ)
    (F : Fin d → Code r M ω)
    (a : ∀ x, Cube x → ∃ i, (F i).Good ε δ x) :
    (1/ε)^(r-d) ≤ Waist.constant r d * (d * (M:ℝ)) := by
  let f (x : Vec r) (i : Fin d) := (F i).analog x 0
  let e := Seed.radix d M
  let G (j : Fin (d*M)) (z : Vec d) :=
    (F (e.symm j).1).decode (e.symm j).2 (fun _ => z (e.symm j).1)
  have fcont : ContinuousOn f (unitBox r) :=
    continuousOn_pi.mpr fun i => (continuous_apply _).comp_continuousOn
      ((F i).control.continuous s)
  rw [← Nat.cast_mul]
  apply Waist.continuous_code fcont u G
  intro x v
  obtain ⟨i,t⟩ := a x v
  refine ⟨e (i,(F i).digital x),?_⟩
  have eq : (fun _ : Fin 1 => f x i) = (F i).analog x := by
    funext j
    rw [Subsingleton.elim j 0]
  simp only [G,Equiv.symm_apply_apply,eq]
  exact (within_dist u.le).mp (t _ (Within.self _ o))

lemma fixed_tail (s : Shape ω) (u : 0 < ε) (o : 0 ≤ δ) (q : 0 ≤ p) (h : p ≤ 1/2)
    (g : Fixed (1+m) ω ε δ p P M) :
    (1/ε)^(m-Seed.allowance p P) ≤ Seed.loss (1+m) * M := by
  obtain ⟨a,F,w⟩ := g
  obtain ⟨_,b,f⟩ := Seed.allowance_spec a q (by linarith)
  let add := Fin.castLE f
  have e (x : Vec (1+m)) (hx : Cube x) : ∃ i, (F (add i)).Good ε δ x := by
    by_contra! j
    let D : Set (Fin P) := {y | ¬ (F y).Good ε δ x}
    have z : (coins P).real D ≤ p := w x hx
    rw [coins_real,div_le_iff₀ (by exact_mod_cast a : (0:ℝ)<P)] at z
    refine b.not_ge (le_trans ?_ z)
    apply Nat.cast_le.mpr
    have q₀ : Seed.allowance p P + 1 = (univ : Finset (Fin (Seed.allowance p P+1))).card :=
      by simp
    rw [q₀]
    apply Finset.card_le_card_of_injOn add
    · intro i _
      simpa [D] using j i
    exact (Fin.castLE_injective f).injOn
  have t := cover s u o (fun i => F (add i)) e
  have z := Seed.bound (c:=Seed.allowance p P+1) (r:=1+m) (ε:=ε)
    (by decide : 0 < 1) (F ⟨0,a⟩).one (by simpa only [mul_one] using t)
  rwa [mul_one,show 1+m-(Seed.allowance p P+1) = m-Seed.allowance p P by omega] at z

def constant (m : ℕ) := max (Seed.loss (1+m)) (cost m)

lemma constant_one (m : ℕ) : 1 ≤ constant m := (Seed.loss_one _).trans (le_max_left _ _)

lemma lower_split (s : Shape ω) (u : 0 < ε) (e : ε ≤ 1) (o : 0 ≤ δ)
    (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2)
    (g : Lottery (1+m) ω ε δ p M)
    (w : (1/ε)^(m-Seed.allowance p P) ≤ constant m * M) :
    fee m P ω ε δ p ≤ constant m * M := by
  refine max_le w ?_
  rcases o.eq_or_lt with z|z
  · subst δ
    have l := one_le_pow₀ (n:=m-Seed.allowance p P) ((one_le_div u).mpr e)
    simpa [rate,stage] using l.trans w
  have H : factor m ≤ constant m := ((((le_max_left (factor m) _).trans
    (le_max_left _ (Waist.constant (1+m) 1))).trans (le_max_left _ _)).trans (le_max_right _ _))
  exact ((public_positive s m u e z v q h).1 M g).trans
    (mul_le_mul_of_nonneg_right H (by positivity))

lemma lower_price (s : Shape ω) (u : 0 < ε) (e : ε ≤ 1) (o : 0 ≤ δ)
    (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2)
    (g : Fixed (1+m) ω ε δ p P M) :
    fee m P ω ε δ p ≤ constant m * M := by
  have w := (fixed_tail s u o q h g).trans
    (mul_le_mul_of_nonneg_right (le_max_left (Seed.loss (1+m)) (cost m)) (by positivity))
  exact lower_split s u e o v q h (g.lottery s) w

theorem prescribed (s : Shape ω) (m : ℕ) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2) :
    let T := fee m P ω ε δ p
    Order (Fixed (1+m) ω ε δ p P) T (constant m) ∧
    Order (fun M => Family (1+m) ω ε δ p M P) T (constant m) := by
  have low := fun (i : ℕ) (g : Fixed (1+m) ω ε δ p P i) => lower_price s u e o v q h g
  obtain ⟨i,f,t⟩ := upper_price s m a u e o v q h
  have y := t.trans (mul_le_mul_of_nonneg_right (le_max_right (Seed.loss (1+m)) (cost m))
    (zero_le_one.trans (fee_one _ _ _ _ _ _)))
  exact ⟨⟨low,i,certified f,y⟩,fun j g => low j (certified g),i,f,y⟩

end
end Channel.Modulus.Seeded
