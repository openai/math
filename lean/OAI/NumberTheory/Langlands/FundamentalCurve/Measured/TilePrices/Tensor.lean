module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Read
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TSym
public import OAI.Analysis.Langlands.Square.SquareDecomp

/-!
# Tensor estimates on tiles

The correct size for a tensor here would be the infimum of the sums of
projective norms after partitioning the tile; this is smaller than raw
projective norm, as mixed terms on disjoint supports go undetected. Instead
of defining this new seminorm, we estimate a payoff: a lower bound for the
projective norm on each tile, which does not decrease upon partitioning.
A null array must have asymptotically nonpositive payoff.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open Analysis.Langlands

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

open Forms Sites

variable [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  [HaveOmega k] {d : Deco B} {f : B ⟶ A.F s}
  {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

/-- Raw tensor reading (only for arrays). -/
abbrev listen (hf : Wide d f) := Square.mapP ((T.read hf).restrictScalars ℝ)

/-- Norm of raw reading. -/
def volume (hf : Wide d f) : Seminorm ℝ (Square ℝ d.O) :=
  (normSeminorm ℝ _).comp (T.listen hf)

lemma volume_eq (hf : Wide d f) (x) : T.volume hf x = ‖T.listen hf x‖ := rfl

lemma volume_sq (hf : Wide d f) (x) : T.volume hf (Square.sq ℝ x) = ‖T.read hf x‖^2 := by
  simp [volume_eq,listen]


lemma volume_split (hf : Wide d f) {l r} (d : Split s l r) (x) :
    T.volume (hf.res d.left) x + T.volume (hf.res d.right) x ≤ T.volume hf x := by
  by_contra! h
  obtain ⟨n,c,v,e,lt⟩ := Square.exists_decomp _ x h
  apply lt.not_ge
  rw [← e]
  rw [volume_eq,volume_eq,map_sum,map_sum]
  refine (add_le_add (norm_sum_le ..) (norm_sum_le ..)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← volume_eq,← volume_eq,map_smul_eq_mul,map_smul_eq_mul,← mul_add,volume_sq,volume_sq,
    ← T.res_read_self hf,← T.res_read_self hf,← T.norm_split d]
  exact le_rfl

lemma volume_bot (hf : Wide d f) (hs : s = ⊥) (x) : T.volume hf x = 0 := by
  subst s
  have h := T.volume_split hf ⟨disjoint_bot_left,sup_idem _⟩ x
  simp only [A.id,Category.comp_id] at h
  exact le_antisymm (by simpa using h) (apply_nonneg ..)

lemma volume_map (hf : Wide d f) (hi : d.Hom c i) {g : C ⟶ A.F s} (hg : Wide c g)
    (sq : i ≫ g = f) (x) :
    T.volume hf x = T.volume hg (Square.map (hi.omap.restrictScalars ℝ) x) := by
  rw [volume_eq,volume_eq]
  congr 1
  induction x using Square.induction_on with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | mul => simp [listen,T.map_read hf hi hg sq]


lemma paid (hf : Wide d f) {b M} (hb : T.Fund f b M) {x e}
    (hx : d.PaidSq b x e) : T.volume hf x ≤ M^2 * e := by
  induction hx with
  | zero => rw [map_zero,mul_zero]
  | add _ _ ih jh =>
    rw [mul_add]
    exact (map_add_le_add ..).trans (add_le_add ih jh)
  | sq c _ h =>
    rw [map_smul_eq_mul,volume_sq,read_symbol,mul_left_comm,← mul_pow,Real.norm_eq_abs]
    gcongr
    exact hb.tail le_rfl hf (by rw [A.id];rfl) h

lemma volume_res (hf : Wide d f) (h : t ≤ s) (a : u ≤ t) :
    T.volume ((hf.res h).res a) = T.volume (hf.res (a.trans h)) := by
  congr 1
  rw [Category.assoc,A.comp]

lemma volume_id (hf : Wide d f) : T.volume (hf.res le_rfl) = T.volume hf := by
  congr 1
  rw [A.id,Category.comp_id]


lemma payoff_q (hf : Wide d f) {x y} (he : d.qsym x = d.qsym y) (p : P.Tile → ℝ)
    (hs : ∀ {s l r}, Split s l r → p s ≤ p l + p r)
    (hp : ∀ t (h : t ≤ s), p t ≤ T.volume (hf.res h) x) :
    p s ≤ T.volume hf y := by
  rw [← T.volume_id hf]
  apply hf.tile_locally (Deco.qsym_eq_iff.mp he)
    (fun t h => p t ≤ T.volume (hf.res h) y)
  · simpa only [T.volume_bot _ rfl] using hp ⊥ bot_le
  · intro t l r h d hl hr
    refine (hs d).trans (le_trans ?_ (T.volume_split _ d y))
    rw [T.volume_res hf,T.volume_res hf]
    exact add_le_add hl hr
  · intro t h a g hg sq e
    apply (hp t h).trans
    rw [T.volume_map (hf.res h) (d.hom_push _) hg sq,T.volume_map (hf.res h) (d.hom_push _) hg sq]
    exact (congrArg (T.volume hg) e).le


theorem payoff (hf : Wide d f) {x} (hx : d.tsq x = 0) (p : ℕ → P.Tile → ℝ)
    (hs : ∀ i {s l r}, Split s l r → p i s ≤ p i l + p i r)
    (hp : ∀ i t (h : t ≤ s), p i t ≤ T.volume (hf.res h) (x i)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, p i s ≤ e i := by
  apply hf.tile_locally (Deco.tsym_zero_locally hx)
    (fun t _ => ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, p i t ≤ e i)
  · exact ⟨_,tendsto_const_nhds,fun i => (hp i ⊥ bot_le).trans (T.volume_bot _ rfl _).le⟩
  · rintro _ _ _ _ d ⟨e,he,hp⟩ ⟨e',he',hp'⟩
    exact ⟨fun i => e i + e' i,by simpa using he.add he', fun i => (hs i d).trans (add_le_add (hp i) (hp' i))⟩
  · rintro t h a g hg sq ⟨b,hb,e,he,hy⟩
    obtain ⟨M,_,hM⟩ := T.fund hg hb
    refine ⟨fun i => M^2 * e i, by simpa using he.const_mul (M^2),fun i => ?_⟩
    obtain ⟨_,hy,eq⟩ := hy i
    refine le_trans ?_ (T.paid hg hM hy)
    let j := d.hom_push (toAway B a)
    apply T.payoff_q hg (eq.trans (j.qmap_qsym (x i))).symm (p i) (hs i)

    intro u a
    rw [← T.volume_map (hf.res (a.trans h)) j _ (by rw [← Category.assoc,sq,Category.assoc,A.comp])]
    exact hp ..


lemma payoff_error {f : B ⟶ A.F ⊤} (hf : Wide d f) {x y : ℕ → Square ℝ d.O}
    (hy : d.tsq y = 0)
    (ht : Tendsto (fun i => T.volume hf (x i - y i)) atTop (𝓝 0))
    (p : ℕ → P.Tile → ℝ)
    (hs : ∀ i {s l r}, Split s l r → p i s ≤ p i l + p i r)
    (hp : ∀ i t, p i t ≤ T.volume (hf.res (t := t) le_top) (x i)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, p i ⊤ ≤ e i := by
  let q i t := p i t - T.volume (hf.res (t := t) le_top) (x i - y i)
  have qs i {s l r} (d : Split s l r) : q i s ≤ q i l + q i r := by
    unfold q
    rw [sub_add_sub_comm]
    apply sub_le_sub (hs i d)
    simpa only [T.volume_res hf] using T.volume_split (hf.res le_top) d (x i - y i)
  have qp i t (h : t ≤ ⊤) : q i t ≤ T.volume (hf.res h) (y i) := by
    unfold q
    rw [sub_le_iff_le_add']
    refine (hp i t).trans ?_
    conv_lhs => rw [← sub_add_cancel (x i) (y i)]
    exact map_add_le_add ..
  obtain ⟨e,he,h⟩ := T.payoff hf hy q qs qp
  refine ⟨fun i => e i + T.volume hf (x i - y i), by simpa using he.add ht,fun i => ?_⟩
  simpa only [q,T.volume_id hf,sub_le_iff_le_add] using h i


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma volume_lower (hf : Wide d f) (g : H →ₗ[ℝ] d.O)
    (hg : ∀ v, ‖T.read hf (g v)‖^2 = P.mass s * ‖v‖^2) (x : Square ℝ H) :
    P.mass s * ‖Square.mapP LinearMap.id x‖ ≤ T.volume hf (Square.map g x) := by
  let j := ((T.read hf).restrictScalars ℝ).comp g
  have e : T.listen hf (Square.map g x) = Square.mapP j x := by
    induction x using Square.induction_on with
    | zero => simp
    | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
    | mul => simp [listen,j]
  rw [volume_eq,e]
  by_contra! h
  obtain ⟨n,c,v,rfl,h⟩ := Square.exists_decomp _ _ h
  apply h.not_ge
  rw [map_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (P.nonneg _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul,Square.mapP_sq,PSquare.norm_sq,LinearMap.id_apply,
    mul_left_comm,← hg]
  exact le_rfl


variable {f : B ⟶ A.F ⊤}

/-- Definite readings of an anchor map. -/
def Definite (hf : Wide d f) (g : H →ₗ[ℝ] d.O) : Prop :=
  ∀ s v, ‖T.read (hf.res (t := s) le_top) (g v)‖^2 = P.mass s * ‖v‖^2

variable {T} {hf : Wide d f} {g : H →ₗ[ℝ] d.O}

lemma Definite.inj (h : T.Definite hf g) : Function.Injective g := by
  refine (injective_iff_map_eq_zero g).mpr fun v hv => ?_
  simpa [hv,P.mass_top,eq_comm] using h ⊤ v

lemma Definite.zero_sq (h : T.Definite hf g) {x : ℕ → Square ℝ H}
    (hx : d.tsq (fun i => Square.map g (x i)) = 0) :
    Tendsto (fun i => Square.mapP LinearMap.id (x i)) atTop (𝓝 0) := by
  let p i s := P.mass s * ‖Square.mapP LinearMap.id (x i)‖
  have hs i {s l r} (d : Split s l r) : p i s ≤ p i l + p i r := by
    unfold p; rw [← d.sup,P.mass_sup d.disjoint,add_mul]
  obtain ⟨e,he,h⟩ := T.payoff hf hx p hs (fun i s _ => T.volume_lower _ _ (h s) (x i))
  exact squeeze_zero_norm (fun i => by simpa [p,P.mass_top] using h i) he

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
