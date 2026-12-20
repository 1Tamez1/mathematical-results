import Channel.LayerRoom
import Channel.ScalarEdge

/-! Encode the arithmetic mean once. From it the receiver recovers
the layer index. Independently enumerate the subsets of each size,
reusing the same alphabet at all layers. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {L ε t : ℝ} {x y : Vec n}

open Presentation.Mesh MeasureTheory

lemma catalog (n : ℕ) :
    ∃ G : ℕ → Fin (center n) → Finset (Fin n), ∀ S : Finset (Fin n), ∃ i, G S.card i = S := by
  let L (d : ℕ) := powersetCard d (univ : Finset (Fin n))
  have a (d : ℕ) : Fintype.card ↥(L d) ≤ center n := by
    simpa [L,center] using Nat.choose_le_middle d n
  let g (d : ℕ) : ↥(L d) → Fin (center n) :=
    Fin.castLE (a d) ∘ Fintype.equivFin _
  have j (d : ℕ) : Function.Injective (g d) :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let G (d : ℕ) (i : Fin (center n)) :=
    if h : ∃ T : ↥(L d), g d T = i then h.choose.val else ∅
  refine ⟨G,fun S => ?_⟩
  let T : ↥(L S.card) := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have v : ∃ A : ↥(L S.card), g S.card A = g S.card T := ⟨T,rfl⟩
  refine ⟨g S.card T,?_⟩
  rw [show G S.card _ = _ from dif_pos v,(j _ v.choose_spec)]

def average (x : Vec n) := (∑ i, x i) / n

lemma average_in (v : Cube x) : 0 ≤ average x ∧ average x ≤ 1 := by
  have z : (∑ i, x i) ≤ (n:ℝ) := by
    simpa using sum_le_sum (s:=univ) (f:=x) (g:=fun _ => (1:ℝ)) (fun i _ => (v i).2)
  exact ⟨div_nonneg (sum_nonneg fun i _ => (v i).1) (by positivity),
    div_le_one_of_le₀ z (by positivity)⟩

lemma average_diff (p : 0 < n) (h : ∀ i, x i ≤ y i+t) :
    average x ≤ average y+t := by
  have g : (0:ℝ) < n := by exact_mod_cast p
  have z := sum_le_sum (s:=univ) (f:=x) (g:=fun i => y i+t) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
  rw [average,average,div_le_iff₀ g,add_mul,div_mul_cancel₀ _ g.ne',mul_comm t]
  exact z

lemma measurable_layer (n : ℕ) (a : ℝ) :
    Measurable (fun s : ℝ => layer n a s) :=
  (show Measurable (min n) from Measurable.of_discrete).comp (measurable_id.div_const a).nat_floor

theorem upper (p : 0 < n) (l : 1 ≤ L) (u : 0 < ε)
    (b : (n:ℝ) ≤ (n+1:ℝ)*(2*ε)) : AllPoints n 1 L ε 0 (center n) := by
  obtain ⟨G,g⟩ := catalog n
  let H (i : Fin (center n)) (t : ℝ) := representative (G (layer n (2*ε) ((n:ℝ)*t)) i) ε
  have e (i) : Measurable (H i) :=
    (show Measurable (fun d => representative (G d i) ε) from Measurable.of_discrete).comp
      ((measurable_layer n _).comp (measurable_id.const_mul _))
  have c : Measurable (average (n:=n)) := by unfold average; fun_prop
  let U (i : Fin (center n)) := {x : Vec n | Within ε x (H i (average x))}
  have v (i) : MeasurableSet (U i) := by
    simp only [U,within_dist u.le]
    exact measurableSet_le (measurable_id.dist ((e i).comp c)) measurable_const
  have w (x : Vec n) (a : Cube x) : ∃ i, x ∈ U i := by
    obtain ⟨S,o,j⟩ := fill p u a b
    obtain ⟨i,r⟩ := g S
    refine ⟨i,?_⟩
    change Within ε x (representative (G (layer n (2*ε) ((n:ℝ)*average x)) i) ε)
    rw [average,mul_div_cancel₀ _ (by exact_mod_cast p.ne' : (n:ℝ) ≠ 0),← o,r]
    exact j
  haveI : NeZero (center n) := ⟨(center_pos n).ne'⟩
  obtain ⟨f,s,d⟩ := Query.label_exists U v
  let J := (Fintype.equivFin (Fin (center n))).symm
  let C : RealCode n 1 (center n) L := {
    analog := fun x _ => average x
    digital := J ∘ f
    decode := fun i z => H i (z 0)
    bounded := fun v _ => average_in v
    lip := by
      intro x y t _ _ t0 g _
      have a := le_mul_of_one_le_left t0 l
      exact ⟨(average_diff p (fun i => (g i).1)).trans (add_le_add le_rfl a),
        (average_diff p (fun i => (g i).2)).trans (add_le_add le_rfl a)⟩ }
  refine ⟨C,⟨(show Measurable J from Measurable.of_discrete).comp s,?_⟩,
    fun x a z r => ?_⟩
  · exact measurable_from_prod_countable_right (fun i => (e i).comp (measurable_pi_apply _))
  have eq := dist_le_zero.mp ((within_dist le_rfl).mp r)
  rw [← eq]
  exact d x (w x a)

end
end Channel.Harper
