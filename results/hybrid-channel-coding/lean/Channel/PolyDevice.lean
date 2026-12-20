import Channel.DirectReadout

/-! Legal polynomial devices. Each busy coordinate affects only one
channel. The same packing bound supplies a short uniform public seed. -/
namespace Channel.Evaluation
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {B s k t m n S P j : ℕ} {σ L δ ε p : ℝ} {x y : Vec (k+m)}

structure Valid (n B s k m S : ℕ) (δ L : ℝ) : Prop where
  levels : 0 < n
  base : 0 < B
  banks : 0 < S
  positive : 0 < δ
  span : amp k s B (4*δ) * (n+2:ℝ) ≤ 1
  speed : 2 * amp k s B (4*δ) * (k+m:ℕ) * n * (k*S:ℕ) ≤ L

variable (b : Valid n B s k m S δ L)

def Valid.device (b : Valid n B s k m S δ L) (h : Bank S (k+m)) : RealCode (k+m) k (count n B s k m) L where
  analog := signal n B s (4*δ) h
  digital := send n B s k m h
  decode a z := entry n B s k m a (reading δ z)
  bounded := by
    intro x v l
    have d := b.positive
    have g : 0 < 4*δ := by positivity
    obtain ⟨e,u⟩ := signal_band n s b.base g h x l
    have w := g.trans_le (amp_ge k s b.base g)
    refine ⟨(by positivity : 0 ≤ amp k s B (4*δ)*↑(coarse n x (l.castAdd m))).trans e,
      u.trans (le_trans ?_ b.span)⟩
    exact mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast coarse_bound n v _) le_rfl) w.le
  lip := by
    intro x y t u v a j l
    have d := b.positive
    have g : 0 < 4*δ := by positivity
    have w := g.trans_le (amp_ge k s b.base g)
    have h₁ := Blend.near n h l (by positivity) _ (movement n s b.base g l) u v a j
    have h₂ := Blend.near n h l (by positivity) _ (movement n s b.base g l) v u a j.flip
    have r := mul_le_mul_of_nonneg_right b.speed a
    exact ⟨h₁.trans (add_le_add le_rfl r),h₂.trans (add_le_add le_rfl r)⟩

lemma Valid.legal (h : Bank S (k+m)) : Legal (b.device h) :=
  ⟨send_borel n B s k m h,table_borel δ (entry n B s k m)⟩

theorem Valid.good (a : 1 ≤ n*ε) (h : Bank S (k+m)) (v : Cube x)
    (t : s ≤ (erased n k h x)ᶜ.card) : (b.device h).Good ε δ x :=
  fun z e => decoded s b.base b.levels b.positive a h v t z e

theorem packed (b : Valid n B (k-j+1) k m S δ L) (jp : j ≤ k) (a : 1 ≤ n*ε)
    (u : P * (k+m).choose j ≤ S^j) (pos : 0 < P) (g : ((k+m).choose j : ℝ) ≤ p*P) :
    Shared (k+m) k L ε δ p (count n B (k-j+1) k m) P := by
  obtain ⟨V,l,v⟩ := small_family b.banks (jp.trans (Nat.le_add_right k m)) u
  let e : (↑V : Type) ≃ Fin P :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,l])
  let f (i : Fin P) := (e.symm i).val
  refine ⟨pos,fun i => b.device (f i),fun i => {x | j ≤ (busy n k (f i) x).card},
    fun i => b.legal _,fun i => busy_borel _ _ _ _,?_,?_⟩
  · intro i x hx z
    exact b.good a _ hx ((survivors (lt_of_not_ge z)).resolve_right (not_lt.mpr jp))
  intro x _
  refine le_trans (Nat.cast_le.mpr ?_) g
  have t : Function.Injective f := fun _ _ c => e.symm.injective (Subtype.ext c)
  refine le_trans (card_le_card_of_injOn f ?_ t.injOn) (spread_count v n k x)
  intro i hi
  exact mem_inter.mpr ⟨(e.symm i).property,mem_filter.mpr ⟨mem_univ _,inFilter (x:=i) hi⟩⟩

theorem family (b : Valid n B (k-j+1) k m S δ L) (u : j ≤ k)
    (a : 1 ≤ n*ε) (v : 0 < p) (e : p ≤ 1) (y : hurdle (k+m) j ≤ p * S^j) :
    Shared (k+m) k L ε δ p (count n B (k-j+1) k m) (seedCount (k+m) j p) := by
  have z := u.trans (Nat.le_add_right k m)
  apply packed b u a _ (seed_positive v z) (seed_lower v _ _)
  have g := mul_le_mul_of_nonneg_right (seed_upper v e z)
    (Nat.cast_nonneg (α:=ℝ) ((k+m).choose j))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ v
  unfold hurdle at y
  linarith

end
end Channel.Evaluation
