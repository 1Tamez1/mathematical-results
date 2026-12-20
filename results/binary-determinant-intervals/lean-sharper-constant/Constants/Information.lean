import Proof.ShortSupport
import Mathlib.Analysis.MeanInequalities

/-! Disjoint information sets of a linear code of large minimum
distance. The multiplicative estimate is an elementary AM–GM argument. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule
open scoped Function Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m d h : ℕ} {W : Submodule K (X → K)}

def Sees (W : Submodule K (X → K)) (S : Finset X) :=
  ∀ v ∈ W, (∀ i ∈ S, v i = 0) → v = 0

def Far (W : Submodule K (X → K)) (m : ℕ) :=
  ∀ v ∈ W, v ≠ 0 → m ≤ (supp v).card

lemma sees_compl (dist : Far W m) (T : Finset X) (small : T.card < m) : Sees W Tᶜ := by
  intro v hv zero
  by_contra no
  have sub : supp v ⊆ T := by
    intro i hi
    by_contra x
    exact (mem_filter.mp hi).2 (zero i (mem_compl.mpr x))
  exact small.not_ge ((dist _ hv no).trans (card_le_card sub))

lemma smaller_code {S : Finset X} (sees : Sees W S) (dim : finrank K W = d+1) :
    ∃ (i : X) (U : Submodule K (X → K)), i ∈ S ∧ U ≤ W ∧ finrank K U = d ∧
      ∀ v, v ∈ U ↔ v ∈ W ∧ v i = 0 := by
  have ex : ∃ v ∈ W, ∃ i ∈ S, v i ≠ 0 := by
    by_contra! h
    have eq : W = ⊥ := bot_unique fun v hv => (mem_bot _).mpr (sees v hv (h v hv))
    rw [eq,finrank_bot] at dim; omega
  obtain ⟨v,hv,i,hi,nz⟩ := ex
  let f : W →ₗ[K] K := (LinearMap.proj i).comp W.subtype
  let U := (LinearMap.ker f).map W.subtype
  have fx : LinearMap.range f = ⊤ := by
    apply top_unique
    intro y _
    refine ⟨(y/v i) • (⟨v,hv⟩ : W),?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ _ nz
  have mem (x : X → K) : x ∈ U ↔ x ∈ W ∧ x i = 0 := by
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨z.property,LinearMap.mem_ker.mp h⟩
    rintro ⟨s,e⟩
    exact ⟨⟨x,s⟩,LinearMap.mem_ker.mpr e,rfl⟩
  refine ⟨i,U,hi,fun x hx => ((mem x).mp hx).1,?_,mem⟩
  have t := f.finrank_range_add_finrank_ker
  rw [fx,finrank_top,finrank_self,dim] at t
  rw [show U = _ from rfl,finrank_map_subtype_eq]; omega

lemma sees_all (W : Submodule K (X → K)) : Sees W univ :=
  fun _ _ h => funext fun i => h i (mem_univ i)

theorem subcode (le : d ≤ finrank K W) : ∃ U ≤ W, finrank K U = d := by
  generalize eq : finrank K W = j at le
  induction j,le using Nat.le_induction generalizing W with
  | base => exact ⟨W,le_rfl,eq⟩
  | succ j _ ih =>
    obtain ⟨_,U,_,le,dim,_⟩ := smaller_code (sees_all W) eq
    obtain ⟨V,v,h⟩ := ih dim
    exact ⟨V,v.trans le,h⟩

lemma information_set {S : Finset X} (sees : Sees W S) (dim : finrank K W = d) :
    ∃ T ⊆ S, T.card = d ∧ Sees W T := by
  induction d generalizing S W with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp dim]
    exact ⟨∅,empty_subset _,rfl,fun _ h _ => (mem_bot _).mp h⟩
  | succ d ih =>
    obtain ⟨i,U,hi,_,u,mem⟩ := smaller_code sees dim
    have rest : Sees U (S.erase i) := by
      intro v hv h
      obtain ⟨w,z⟩ := (mem v).mp hv
      apply sees v w
      intro j hj
      rcases eq_or_ne j i with rfl|e
      · exact z
      exact h _ (mem_erase.mpr ⟨e,hj⟩)
    obtain ⟨T,ts,sz,vis⟩ := ih rest u
    refine ⟨insert i T,insert_subset hi (ts.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem (fun e => notMem_erase _ _ (ts e)),sz]
    intro v hv hh
    exact vis v ((mem v).mpr ⟨hv,hh _ (mem_insert_self _ _)⟩)
      fun j hj => hh _ (mem_insert_of_mem hj)

theorem disjoint_information (dist : Far W m) (dim : finrank K W = d) (pd : 0 < d)
    (room : h*d ≤ m) :
    ∃ S : Fin h → Finset X, (∀ i, (S i).card = d ∧ Sees W (S i)) ∧ Pairwise (Disjoint on S) := by
  induction h with
  | zero => exact ⟨Fin.elim0,by intro i; exact Fin.elim0 i,by intro i; exact Fin.elim0 i⟩
  | succ h ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨S,sz,pair⟩ := ih (by omega)
    let T := univ.biUnion S
    have small : T.card < m := by
      apply lt_of_le_of_lt card_biUnion_le
      simp only [fun i => (sz i).1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    obtain ⟨U,sub,card,ok⟩ := information_set (sees_compl dist T small) dim
    have dis (i) : Disjoint U (S i) := by
      apply disjoint_left.mpr
      intro j hj hj'
      exact mem_compl.mp (sub hj) (mem_biUnion.mpr ⟨i,mem_univ _,hj'⟩)
    refine ⟨Fin.cons U S,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨card,ok⟩
      | succ i => exact sz i
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => dis _
    · exact fun _ => (dis _).symm
    exact fun h => pair (fun e => h (congrArg Fin.succ e))

variable [Fintype K]

lemma restriction_bijective {S : Finset X} (dim : finrank K W = S.card)
    (vis : Sees W S) : Function.Bijective (fun v : W => fun i : S => v.val i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro v w eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply vis _ (W.sub_mem v.property w.property)
    exact fun i hi => sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  rw [Fintype.card_congr (Module.finBasis K W).equivFun.toEquiv, Fintype.card_fun,
    Fintype.card_fin, dim, Fintype.card_fun,Fintype.card_coe]

lemma product_average {I : Type} [Fintype I] [Nonempty I] (u : I → ℝ)
    (pos : ∀ i, 0 ≤ u i) :
    ∏ i, u i ≤ 𝔼 i, u i ^ Fintype.card I := by
  let t := Fintype.card I
  have p : 0 < (t:ℝ) := by exact_mod_cast Fintype.card_pos
  have g := Real.geom_mean_le_arith_mean univ (fun _ : I => 1)
    (fun i => u i ^ t) (fun _ _ => zero_le_one) (by simpa using p)
    (fun i _ => pow_nonneg (pos i) _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Finset.prod_pow] at g
  rw [Fintype.expect_eq_sum_div_card]
  have z : ((∏ i, u i)^t) ^ (t:ℝ)⁻¹ = ∏ i, u i := by
    rw [← rpow_natCast_mul (prod_nonneg fun i _ => pos i),mul_inv_cancel₀ p.ne',rpow_one]
  change ((∏ i, u i)^t) ^ (t:ℝ)⁻¹ ≤ _ at g
  rw [z] at g
  exact g

end
end BD.Optim
