import Constants.Certificates

/-! All possible restrictions of binary rows to a very short set
form a small dictionary independent of the ambient dimension and the
field of the hidden relation. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {A : Square n}

def word (S : Finset (Fin n)) (x : Fin n → ℤ) := fun j : S => decide (x j.val = 1)
def words (S : Finset (Fin n)) (A : Square n) : Set (S → Bool) :=
  Set.range fun i => word S (A i)

lemma same_screen {K : Type} [Field K] {B : Square n} {S : Finset (Fin n)}
    (b : Binary A) (c : Binary B) (e : words S A = words S B) (i : Fin n) :
    vec K (A i) ∈ screen K B S univ := by
  have v : word S (A i) ∈ words S B := e ▸ Set.mem_range_self i
  obtain ⟨j,h⟩ := v
  have sub : supp (vec K (A i) - vec K (B j)) ⊆ Sᶜ := by
    intro l hl
    have ne := (mem_filter.mp hl).2
    apply mem_compl.mpr
    intro mem
    have p : word S (B j) ⟨l,mem⟩ = word S (A i) ⟨l,mem⟩ := congrFun h _
    apply ne
    rcases b i l with u|u <;> rcases c j l with t|t <;> simp [vec,word,u,t] at p ⊢
  exact ((screen K B S univ).sub_mem_iff_left
    (screen_rows (mem_rows (mem_univ j)))).mp (screen_axes (axes_of_support sub))

lemma dictionary (r : Rate) (b : Binary A) (S : Finset (Fin n)) (V : Set (S → Bool)) :
    (model r n).prob (fun w => words S (draw A w) = V ∧
      ∃ q : Place, Hidden (FieldAt q) (draw A w) S univ) ≤ (single r S.card)^n := by
  let μ := model r n
  by_cases ok : ∃ w, words S (draw A w) = V ∧ ∃ q : Place, Hidden (FieldAt q) (draw A w) S univ
  case neg =>
    exact (μ.zero_prob (fun w h => ok ⟨w,h⟩)).le.trans (pow_nonneg (single_nn _ _) _)
  obtain ⟨w,e,q,hid⟩ := ok
  let K := FieldAt q
  let U := screen K (draw A w) S univ
  have spread : Spread U S.card 1 := spread_one (card_le_card
    (show S ⊆ outside U from fun i hi => mem_outside.mpr (hid i hi)))
  let P (i : Fin n) (v : Table n) := vec K (line A i (v i)) ∈ U
  have m : μ.prob (fun v => ∀ i ∈ univ, P i v) ≤ (single r S.card)^(univ : Finset (Fin n)).card := by
    apply Law.many _ P univ (single_nn r _)
    · intro i _ j _ lt v x hx
      simpa only [P,Function.update_of_ne lt.ne] using hx
    intro i _ v
    simp only [P,Function.update_self]
    have u := conditional_bound r (singleAllowance r)
      (by intro l; unfold singleAllowance; split <;> norm_num)
      (by intro d; simp [singleAllowance]) (Flip.single_step r)
      (A i) (b i) U 0 ∅ (d:=S.card) (by simp) spread
    simpa [line,trial,singleAllowance,single] using u
  rw [card_univ,Fintype.card_fin] at m
  apply le_trans _ m
  apply μ.prob_mono
  intro v hv i _
  exact same_screen (binary b v) (binary b w) (hv.1.trans e.symm) i

theorem patterns (r : Rate) (b : Binary A) (d : ℕ) :
    (model r n).prob (fun w => ∃ S : Finset (Fin n), S.card = d ∧
      ∃ q : Place, Hidden (FieldAt q) (draw A w) S univ) ≤
    (n.choose d:ℝ) * (2^(2^d:ℕ) * (single r d)^n) := by
  apply Law.subsets
  intro S hs
  let μ := model r n
  have c := μ.index (fun V => dictionary r b S V)
  rw [Fintype.card_set,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hs,Nat.cast_pow,
    Nat.cast_ofNat] at c
  exact (μ.prob_mono (fun w hw => ⟨words S (draw A w),rfl,hw⟩)).trans c

end
end BD.Optim.Fast
