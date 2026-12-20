import Channel.OneSymbol
import Channel.PairTest

/-! Sharp finite counting at both ends of a channel. Closed noise
balls include the midpoint when the signal gap is twice the noise. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory Digital Finset
open scoped Classical
noncomputable section

variable {n m k r M : ℕ} {L ε δ p : ℝ} {C : RealCode r k M L}

def perAxis (d : ℝ) := ⌈1/(2*d)⌉₊

lemma centers (d : 0 < δ) (k : ℕ) :
    ∃ (f : Vec k → Fin (perAxis δ ^ k)) (g : Fin (perAxis δ ^ k) → Vec k),
      ∀ x, Cube x → Within δ x (g (f x)) := by
  obtain ⟨f,g,_,h⟩ := labels k d
  exact ⟨f,g,h⟩

lemma close_pair {ι : Type} [Fintype ι] (f : ι → Vec k) (v : ∀ i, Cube (f i))
    (p : 0 < m) (a : m^k < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ Within (1/(m:ℝ)) (f i) (f j) := by
  have b : 0 < (m:ℝ) := by exact_mod_cast p
  let δ := 1/(2*(m:ℝ))
  have d : 0 < δ := by unfold δ; positivity
  have c : perAxis δ = m := by
    have e : 1/(2*δ) = m := by unfold δ; field_simp
    rw [perAxis,e,Nat.ceil_natCast]
  obtain ⟨tag,g,h⟩ := centers d k
  by_contra! e
  have inj : Function.Injective (tag ∘ f) := by
    intro i j w
    change tag (f i) = tag (f j) at w
    by_contra r
    have z := h (f i) (v i)
    rw [w] at z
    have q := z.triangle (h _ (v j))
    rw [show δ+δ = 1/(m:ℝ) by unfold δ; ring] at q
    exact e i j r q
  exact a.not_ge (by simpa [c] using Fintype.card_le_of_injective (tag ∘ f) inj)

lemma pair {x y : Vec r} (a : C.Good ε δ x) (b : C.Good ε δ y)
    (e : C.digital x = C.digital y) (u : Within (2*δ) (C.analog x) (C.analog y)) :
    Within (2*ε) x y := by
  rw [two_mul] at u ⊢
  obtain ⟨z,g,h⟩ := Sample.common u
  have w := a z g
  rw [e] at w
  exact w.triangle (b z h)

lemma distinct {ι : Type} [Fintype ι] (f : ι → Vec r)
    (v : ∀ i, Cube (f i)) (g : ∀ i, C.Good ε δ (f i)) (d : 0 < δ)
    (s : ∀ i j, Within (2*ε) (f i) (f j) → i = j) :
    Fintype.card ι ≤ M * perAxis δ ^ k := by
  obtain ⟨tag,y,h⟩ := centers d k
  let z (i) := (C.digital (f i),tag (C.analog (f i)))
  have inj : Function.Injective z := by
    intro i j e
    have w := h _ (C.bounded (v i))
    rw [show tag (C.analog (f i)) = tag (C.analog (f j)) from congrArg Prod.snd e] at w
    exact s _ _ (pair (g i) (g j) (congrArg Prod.fst e) (by
      rw [two_mul]
      exact w.triangle (h _ (C.bounded (v j)))))
  simpa using Fintype.card_le_of_injective z inj

theorem arbitrary (t : 0 < ε) (d : 0 < δ) (h : Worst r k L ε δ p M) :
    (1-p)*(perAxis ε:ℝ)^r ≤ M * (perAxis δ:ℝ)^k := by
  obtain ⟨f,v,s⟩ := Digital.packing r t
  have pos := count_pos r t
  obtain ⟨A,_,E,e,b,g⟩ := h _ (finite_prior pos v)
  rw [← Query.prob_event (show Measurable f from Measurable.of_discrete) e,
    coins_real,div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < Digital.count r ε)] at b
  let S := univ.filter (fun i => f i ∉ E)
  have w := distinct (C:=A) (fun i : S => f i) (fun i => v i)
    (fun i => g _ (v i) (mem_filter.mp i.property).2) d (fun i j a => Subtype.ext (s i j
      (by rwa [← two_mul])))
  rw [Fintype.card_coe] at w
  have y := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => f i ∈ E)
  rw [card_univ,Fintype.card_fin] at y
  have q : ((univ.filter (fun i => f i ∈ E)).card:ℝ) + S.card = Digital.count r ε := by
    exact_mod_cast y
  have j : ((1-p)*(Digital.count r ε:ℝ)) ≤ S.card := by
    change ((univ.filter fun i => f i ∈ E).card:ℝ) ≤ p*Digital.count r ε at b
    linarith
  have c := j.trans (Nat.cast_le (α:=ℝ).mpr w)
  simpa only [Digital.count,perAxis,Nat.cast_pow,Nat.cast_mul] using c

theorem volume_zero (t : 0 < ε) (d : 0 < δ) (h : Pass C (uniform r) ε δ 0) :
    perAxis ε ^ r ≤ M * perAxis δ ^ k := by
  obtain ⟨_,E,e,b,g⟩ := h
  obtain ⟨n,h,q,_⟩ := tune t
  have f : ∃ η > 0, (n:ℝ)*(2*(η+ε)) < 1 := by
    by_cases z : n = 0
    · exact ⟨1,one_pos,by simp [z]⟩
    have p : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    refine ⟨(1-n*(2*ε))/(4*n),div_pos (by linarith) (by positivity),?_⟩
    field_simp
    nlinarith
  obtain ⟨η,s,l⟩ := f
  choose x hx near using fun i : Digits n r =>
    Metric.mem_closure_iff.mp (uniform_dense e b (vertex_cube i)) η s
  have w := distinct (C:=C) x (fun i => (hx i).1) (fun i => g _ (hx i).1 (hx i).2) d
  have a : ∀ i j, Within (2*ε) (x i) (x j) → i = j := by
    intro i j v
    apply packed l
    have u := (within_dist s.le).mpr (near i).le
    have z := (within_dist s.le).mpr (near j).le
    intro r
    constructor <;> linarith [(u r).1,(u r).2,(z r).1,(z r).2,(v r).1,(v r).2]
  simpa [Digits,perAxis,h] using w a

end
end Channel.Packing
