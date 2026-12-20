import Channel.ExactLower

/-! Retain a cyclic window of M labels out of B. The Borel covering
choice resolves all geometric boundary ties before applying the shift. -/
namespace Channel.Digital
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r k B M : ℕ} {L ε δ p : ℝ} {x : Vec r}

def squeeze (a : 0 < M) (i : Fin B) : Fin M :=
  if v : i.val < M then ⟨i.val,v⟩ else ⟨0,a⟩

lemma cast_squeeze (a : 0 < M) (b : M ≤ B) (i : Fin B) (g : i.val < M) :
    Fin.castLE b (squeeze a i) = i := by
  rw [squeeze,dif_pos g]
  rfl

variable [NeZero B]

lemma cyclic_count (b : M ≤ B) (j : Fin B) (q : (1-p)*B ≤ M) :
    ((univ.filter (fun i : Fin B => ¬(i+j).val < M)).card:ℝ) ≤ p*B := by
  let S := univ.filter (fun i : Fin B => (i+j).val < M)
  have f : M ≤ S.card := by
    conv_lhs => rw [← Fintype.card_fin M,← card_univ]
    refine card_le_card_of_injOn (fun i => Fin.castLE b i - j) ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,by rw [sub_add_cancel]; exact i.isLt⟩
    intro i _ z _ e
    have d := sub_left_inj.mp e
    exact Fin.ext (congrArg (fun y : Fin B => y.val) d)
  have e := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i : Fin B => (i+j).val < M)
  rw [card_univ,Fintype.card_fin] at e
  have t : (S.card:ℝ) + (univ.filter (fun i : Fin B => ¬(i+j).val < M)).card = B := by
    exact_mod_cast e
  linarith [show (M:ℝ) ≤ S.card by exact_mod_cast f]

def shift (k : ℕ) (l : 0 ≤ L) (a : 0 < M) (b : M ≤ B)
    (f : Vec r → Fin B) (g : Fin B → Vec r) (i : Fin B) : RealCode r k M L where
  analog _ := 0
  bounded _ _ := ⟨le_rfl,zero_le_one⟩
  lip _ _ h _ := Within.self _ (mul_nonneg l h)
  digital x := squeeze a (i + f x)
  decode j _ := g (Fin.castLE b j - i)

lemma cyclic (k : ℕ) (δ : ℝ) (l : 0 ≤ L) (a : 0 < M) (b : M ≤ B)
    {f : Vec r → Fin B} {g : Fin B → Vec r} (h : Measurable f)
    (t : ∀ x, Cube x → Within ε x (g (f x))) (q : (1-p)*B ≤ M) :
    Shared r k L ε δ p M B := by
  let E (i : Fin B) := {x | ¬ (i+f x).val < M}
  refine ⟨NeZero.pos _,shift k l a b f g,E,fun i => ⟨?_,?_⟩,?_,?_,?_⟩
  · exact (show Measurable (fun j => squeeze a (i+j)) from Measurable.of_discrete).comp h
  · exact (show Measurable (fun j => g (Fin.castLE b j - i)) from Measurable.of_discrete).comp
      measurable_fst
  · intro i
    exact h (show MeasurableSet {j | ¬ (i+j).val < M} from .of_discrete)
  · intro i x v w _ _
    have z : (i+f x).val < M := not_not.mp w
    change Within ε x (g (Fin.castLE b (squeeze a (i+f x)) - i))
    rw [cast_squeeze _ _ _ z,add_sub_cancel_left]
    exact t x v
  intro x _
  refine le_trans ?_ (cyclic_count b (f x) q)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  simp only [mem_filter,E,Set.mem_setOf_eq] at hi ⊢
  exact hi

lemma exact_upper (r k : ℕ) (δ : ℝ) (l : 0 ≤ L) (u : 0 < ε) (v : 0 ≤ p) (e : p < 1) :
    Shared r k L ε δ p (codeSize r ε p) (count r ε) := by
  obtain ⟨f,g,h,t⟩ := labels r u
  have a := count_pos r u
  haveI : NeZero (count r ε) := ⟨a.ne'⟩
  have w : 0 < (count r ε:ℝ) := by exact_mod_cast a
  exact cyclic k δ l (Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr e) w))
    (Nat.ceil_le.mpr (mul_le_of_le_one_left w.le (by linarith))) h t (Nat.le_ceil _)

end
end Channel.Digital
