import Constants.AffineMean

/-! Exact pivot price for an envelope of absolute affine functions.
Each fixed complement of the pivot coordinates permits at most one hit. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def vecBit (w : X → Bool) (i : X) := token (w i)

def Envelope (f : (X → Bool) → ℝ) :=
  ∀ v, ∃ g, Form g ∧ f v = |g v| ∧ ∀ w, |g w| ≤ f w

def middleSize (d : ℕ) := d.choose (d/2)
def firstRisk (d : ℕ) : ℝ := 1 / (middleSize d:ℝ)

lemma middle_pos (d : ℕ) : 0 < middleSize d := Nat.choose_pos (by omega)
lemma first_nn (d : ℕ) : 0 ≤ firstRisk d := by unfold firstRisk;positivity
lemma first_le (d : ℕ) : firstRisk d ≤ 1 :=
  div_le_self (by norm_num) (by exact_mod_cast middle_pos d)

lemma envelope_nonneg {f : (X → Bool) → ℝ} (h : Envelope f) (w : X → Bool) : 0 ≤ f w := by
  obtain ⟨g,_,e,_⟩ := h w
  rw [e];exact abs_nonneg _

lemma complement (V : Submodule K (X → K)) (d : ℕ)
    (h : finrank K V + d = Fintype.card X) :
    ∃ S : Finset X, S.card = d ∧ V ⊓ axes K S = ⊥ := by
  obtain ⟨S,_,he,hc⟩ := pivots V pick univ
  have top : rows K (pick (X:=X)) univ = ⊤ := axes_all
  rw [top,sup_top_eq] at he
  rw [top,sup_top_eq,finrank_top,finrank_pi] at hc
  have a := finrank_sup_add_finrank_inf_eq V (axes K S)
  change V ⊔ axes K S = ⊤ at he
  rw [he,finrank_top,finrank_pi,axes_rank] at a
  exact ⟨S,by omega,Submodule.finrank_eq_zero.mp (by omega)⟩

lemma one_completion {V : Submodule K (X → K)} {S : Finset X}
    (disj : V ⊓ axes K S = ⊥) {v w : X → Bool}
    (a : vec K (vecBit v) ∈ V) (b : vec K (vecBit w) ∈ V)
    (same : ∀ i, i ∉ S → v i = w i) : v = w := by
  have g : vec K (vecBit v)-vec K (vecBit w) ∈ axes K S := by
    apply axes_of_support
    intro i hi
    by_contra no
    apply (mem_filter.mp hi).2
    simp [vec,vecBit,same _ no]
  have z : vec K (vecBit v)-vec K (vecBit w) ∈ V ⊓ axes K S := ⟨V.sub_mem a b,g⟩
  rw [disj,Submodule.mem_bot,sub_eq_zero] at z
  funext i
  have eq := congrFun z i
  simp only [vec,vecBit] at eq
  cases h : v i <;> cases t : w i <;> simp [h,t,token] at eq ⊢

abbrev matchBits (S : Finset X) := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)

lemma partial_form {g : (X → Bool) → ℝ} (a : Form g) (S : Finset X)
    (v : {i // i ∉ S} → Bool) : Form (fun w => g ((matchBits S).symm (w,v))) := by
  obtain ⟨c,u,h⟩ := a
  refine ⟨c+∑ i : {i // i ∉ S}, u i * (token (v i):ℝ),
    fun i : S => u i,fun w => ?_⟩
  let e := matchBits S
  have left (i : S) : e.symm (w,v) i = w i :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply (w,v))) i
  have right (i : {i // i ∉ S}) : e.symm (w,v) i = v i :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (w,v))) i
  dsimp only
  rw [h,←Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S)]
  simp only [←show e = matchBits S from rfl,left,right]
  rw [←add_assoc,add_right_comm]
  congr 2
  ext i; simp

lemma one_rare {g : (J → Bool) → ℝ} (f : (J → Bool) → ℝ)
    (hv : Form g) (bound : ∀ w, |g w| ≤ f w) (v : J → Bool) :
    middleSize (Fintype.card J) * |g v| ≤ ∑ w, f w := by
  have z := (mean_abs g hv v).trans (expect_le_expect (s:=univ) (fun w _ => bound w))
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,influence,voteMass,Nat.add_sub_cancel,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)] at z
  exact z

lemma rare_bound {f : (X → Bool) → ℝ} (env : Envelope f) (V : Submodule K (X → K))
    (d : ℕ) (h : finrank K V+d = Fintype.card X) :
    (𝔼 w, f w * flag (vec K (vecBit w) ∈ V)) ≤ firstRisk d * 𝔼 w, f w := by
  obtain ⟨S,sz,disj⟩ := complement V d h
  let e := matchBits S
  let F (w) := f w * flag (vec K (vecBit w) ∈ V)
  change (𝔼 w, F w) ≤ _
  rw [←Fintype.expect_equiv e.symm (F ∘ e.symm) F (fun _ => rfl),
    ←Fintype.expect_equiv e.symm (f ∘ e.symm) f (fun _ => rfl),avg_prod,avg_prod,
    expect_comm,expect_comm (s:=univ) (t:=univ) (f:=fun a b => (f ∘ e.symm) (a,b)),mul_expect]
  apply expect_le_expect
  intro v _
  let b (w : S → Bool) := e.symm (w,v)
  have unique (w u : S → Bool) (hw : vec K (vecBit (b w)) ∈ V) (hu : vec K (vecBit (b u)) ∈ V) :
      w = u := by
    have same : b w = b u := one_completion disj hw hu fun i hi => by
      have c : (e (b w)).2 = (e (b u)).2 := by simp [b]
      exact congrFun c ⟨i,hi⟩
    exact congrArg Prod.fst (e.symm.injective same)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases some : ∃ w, vec K (vecBit (b w)) ∈ V
  case neg =>
    apply le_trans (b:=0)
    · apply sum_nonpos
      intro i _
      change f (b i) * flag (vec K (vecBit (b i)) ∈ V) ≤ 0
      rw [flag_not _ (fun h => some ⟨i,h⟩),mul_zero]
    exact mul_nonneg (first_nn _) (sum_nonneg fun _ _ => envelope_nonneg env _)
  obtain ⟨w,hw⟩ := some
  rw [sum_eq_single w]
  · change f (b w) * flag (vec K (vecBit (b w)) ∈ V) ≤ _
    rw [flag_of _ hw,mul_one,firstRisk,one_div,inv_mul_eq_div,
      le_div_iff₀' (by exact_mod_cast middle_pos d : 0 < (middleSize d:ℝ))]
    obtain ⟨g,ag,eq,bound⟩ := env (b w)
    rw [eq,←sz,←Fintype.card_coe]
    exact one_rare (fun i => f (b i)) (partial_form ag S v) (fun _ => bound _) w
  · intro i _ ne
    change f (b i) * flag (vec K (vecBit (b i)) ∈ V) = 0
    rw [flag_not _ (fun hi => ne (unique _ _ hi hw)),mul_zero]
  · simp

end
end BD.Optim.Amplify
