import Proof.Law

/-! A finite sampling process with a terminal value. The second sample
space in a composition is allowed to depend on the first observation. -/
namespace BD
open Finset
open scoped Classical BigOperators
noncomputable section

universe u v
structure Draw (A : Type u) where
  Ω : Type
  [count : Fintype Ω]
  law : Law Ω
  out : Ω → A

attribute [instance] Draw.count

namespace Draw
variable {A : Type u} {B : Type v} {I : Type} [Fintype I] [Nonempty I]

def prob (μ : Draw A) (P : A → Prop) : ℝ := μ.law.prob fun w => P (μ.out w)

def sample (f : I → A) : Draw A where
  Ω := I
  law := {
    mass := fun _ => (Fintype.card I:ℝ)⁻¹
    nn := fun _ => by positivity
    total := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
  }
  out := f

def pure (x : A) := sample (fun _ : Unit => x)

def map (μ : Draw A) (f : A → B) : Draw B where
  Ω := μ.Ω
  law := μ.law
  out := f ∘ μ.out

def bind (μ : Draw A) (f : A → Draw B) : Draw B where
  Ω := Σ i : μ.Ω, (f (μ.out i)).Ω
  law := {
    mass := fun z => μ.law.mass z.1 * (f (μ.out z.1)).law.mass z.2
    nn := fun z => mul_nonneg (μ.law.nn _) ((f _).law.nn _)
    total := by
      rw [Fintype.sum_sigma]
      simp only [← mul_sum,Law.total,mul_one]
  }
  out := fun z => (f (μ.out z.1)).out z.2

lemma sample_prob (f : I → A) (P : A → Prop) :
    (sample f).prob P = pr (fun i => P (f i)) := by
  change (∑ i, (Fintype.card I:ℝ)⁻¹ * flag (P (f i))) = _
  rw [←mul_sum,pr,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

lemma pure_prob (a : A) (P : A → Prop) : (pure a).prob P = flag (P a) := by
  rw [pure,sample_prob,pr,Fintype.expect_const]

lemma map_prob (μ : Draw A) (f : A → B) (P : B → Prop) :
    (μ.map f).prob P = μ.prob (fun a => P (f a)) := rfl

lemma bind_prob (μ : Draw A) (f : A → Draw B) (P : B → Prop) :
    (μ.bind f).prob P = μ.law.E fun i => (f (μ.out i)).prob P := by
  change (∑ z : Σ i : μ.Ω, (f (μ.out i)).Ω, (μ.law.mass z.1 *
    (f (μ.out z.1)).law.mass z.2) * flag (P ((f (μ.out z.1)).out z.2))) = _
  rw [Fintype.sum_sigma]
  simp only [Law.E,prob,Law.prob,mul_sum,mul_assoc]

lemma nn (μ : Draw A) (P : A → Prop) : 0 ≤ μ.prob P := μ.law.prob_nonneg _
lemma le_one (μ : Draw A) (P : A → Prop) : μ.prob P ≤ 1 := μ.law.prob_le _

lemma mono (μ : Draw A) {P Q : A → Prop} (h : ∀ a, P a → Q a) : μ.prob P ≤ μ.prob Q :=
  μ.law.prob_mono fun i => h (μ.out i)

lemma bind_ge {μ : Draw A} {P : A → Prop} {Q : B → Prop} {a b : ℝ} {f : A → Draw B}
    (h : a ≤ μ.prob P) (hb : 0 ≤ b) (s : ∀ x, P x → b ≤ (f x).prob Q) :
    a*b ≤ (μ.bind f).prob Q := by
  rw [bind_prob]
  apply (mul_le_mul_of_nonneg_right h hb).trans
  rw [mul_comm,prob,Law.prob,←Law.factor]
  apply Law.mono
  intro i
  by_cases e : P (μ.out i)
  · rw [flag_of _ e,mul_one]
    exact s _ e
  rw [flag_not _ e,mul_zero]
  exact nn _ _

lemma compl (μ : Draw A) (P : A → Prop) :
    μ.prob (fun a => ¬P a) = 1 - μ.prob P := by
  rw [eq_sub_iff_add_eq,prob,prob,Law.prob,Law.prob,←Law.add,←μ.law.const 1]
  apply congrArg μ.law.E
  funext i
  by_cases a : P (μ.out i) <;> simp [flag,a]

end Draw

end
end BD
