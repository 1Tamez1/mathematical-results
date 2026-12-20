import Presentation.SlotPhase

/-! Offset schedules, the shifted vector of bins and an elementary
bound on the number of erased channels. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

abbrev Bank (S r : ℕ) := Fin r → Fin S

def assign (b : Fin S) (l : Fin k) := k*b.val + l.val

lemma assign_lt (b : Fin S) (l : Fin k) : assign b l < k*S := by
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left k b.isLt)
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left l.isLt _

def coarse (n : ℕ) (x : Vector r) : Fin r → ℕ := fun i => bin n (x i)

def change (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vector r) : Fin r → Fin 2 :=
  fun i => extra n (k*S) (assign (h i) l) (x i)

def stage (n : ℕ) (h : Bank S r) (l : Fin k) (x : Vector r) : Fin r → ℕ :=
  coarse n x + fun i => (change n h l x i).val

def erased (n k : ℕ) (h : Bank S r) (x : Vector r) :=
  univ.filter (fun l : Fin k => ∃ i, tick n (k*S) (x i) = assign (h i) l)

def busy (n k : ℕ) (h : Bank S r) (x : Vector r) :=
  univ.filter (fun i => (h i).val = tick n (k*S) (x i) / k)

lemma few_erasures (n k : ℕ) (h : Bank S r) (x : Vector r) :
    (erased n k h x).card ≤ (busy n k h x).card := by
  let f (i : Fin r) := tick n (k*S) (x i) % k
  refine le_trans (b:=(image f (busy n k h x)).card) ?_ card_image_le
  refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
  intro l t
  obtain ⟨i,p⟩ := (mem_filter.mp t).2
  have v := Nat.zero_lt_of_lt l.isLt
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [p,assign,Nat.mul_add_div v,Nat.div_eq_of_lt l.isLt,add_zero]
  unfold f
  rw [p,assign,Nat.mul_add_mod,Nat.mod_eq_of_lt l.isLt]

lemma safe_tick {h : Bank S r} {x : Vector r} (b : l ∉ erased n k h x) (i : Fin r) :
    tick n (k*S) (x i) ≠ assign (h i) l :=
  fun t => b (mem_filter.mpr ⟨mem_univ _,i,t⟩)

lemma survivors {h : Bank S r} {x : Vector r}
    (b : (busy n k h x).card < j) : k-j+1 ≤ (erased n k h x)ᶜ.card ∨ k < j := by
  rw [card_compl,Fintype.card_fin]
  have := few_erasures n k h x
  omega

end
end Presentation.Mesh
