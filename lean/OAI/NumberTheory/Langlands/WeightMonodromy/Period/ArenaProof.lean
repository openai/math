module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pole
public import OAI.NumberTheory.Langlands.Tower.Move
public import OAI.NumberTheory.Langlands.Tower.GaussResults.Gauss
import OAI.NumberTheory.Langlands.Tower.JensenProofs
import OAI.NumberTheory.Langlands.Tower.TiltOps
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Adic Tower

namespace Swing

variable {p : ℕ} [Fact p.Prime]

local notation "C♭" => Tilt p (Cp p)
local notation "End" => C♭ →+* C♭

/-- A tilt embedding fixing constants on finite fields. -/
structure Swings (y : End) : Prop where
  scale : ∃ c : ℝ, 0 < c ∧ ∀ a, ‖y a‖ = ‖a‖ ^ c
  fix (a : C♭) (m : ℕ) : 0 < m → a ^ p ^ m = a → y a = a

def post (k : ℕ) (y : End) : End := (iterateFrobenius _ p k).comp y

variable {z : Tilt p (Cp p)} {y : Tilt p (Cp p) →+* Tilt p (Cp p)} {w : ℝ}

lemma Swings.int (h : Swings y) (a) (ha : ‖a‖ ≤ 1) : ‖y a‖ ≤ 1 := by
  obtain ⟨_, hc, eq⟩ := h.scale
  rw [eq]
  exact Real.rpow_le_one (norm_nonneg _) ha hc.le

lemma Swings.finite (h : Swings y) (k) : FiniteFrob (post k y) k := by
  intro a m hm ha
  exact congrArg (· ^ p ^ k) (h.fix a m hm ha)

structure Spike (z : C♭) (w : ℝ) : Prop where
  gen : Param.Generates z
  depth : Depth p z w
  pos : 0 < w

lemma Spike.lt (h : Spike z w) : ‖z‖ < 1 := by
  rw [h.depth.norm_eq, ← pRad_zero p, pRad_lt_pRad]
  exact h.pos

lemma Swings.post_norm (h : Swings y) (hz : Spike z w) (k)
    (he : ‖post k y z‖ = ‖z‖) (a) : ‖post k y a‖ = ‖a‖ := by
  obtain ⟨c, _, hc⟩ := h.scale
  have eq (b) : ‖post k y b‖ = ‖b‖ ^ (c * (p ^ k : ℕ)) := by
    change ‖y b ^ _‖ = _
    rw [norm_pow, hc, Real.rpow_mul_natCast (norm_nonneg _)]
  have anti := Real.strictAnti_rpow_of_base_lt_one hz.depth.shallow.norm_pos hz.lt
  have e : c * (p ^ k : ℕ) = 1 := anti.injective (by rw [← eq, he, Real.rpow_one])
  rw [eq, e, Real.rpow_one]

open IntermediateField in
lemma bijective {g : End} (hg : ∀ a, ‖g a‖ = ‖a‖)
    (hz : Param.Generates z) (he : g z = z) : Function.Bijective g := by
  have hi : Isometry g := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  refine ⟨g.injective, hz g.fieldRange ⟨z, he⟩ hi.isClosedEmbedding.isClosed_range ?_⟩
  have : IsAlgClosed g.fieldRange := .of_ringEquiv _ _ (RingEquiv.ofBijective
    g.rangeRestrictField ⟨g.rangeRestrictField.injective, by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩⟩)
  intro a ha
  have := adjoin.finiteDimensional ha
  obtain ⟨x, hx⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := g.fieldRange)).2
    (⟨a, mem_adjoin_simple_self _ _⟩ : g.fieldRange⟮a⟯)
  rw [← show x.val = a from congrArg Subtype.val hx]
  exact x.prop

structure Star (z : C♭) (k : ℕ) (y : End) : Prop extends Swings y where
  lock : post k y z = z

variable {k : ℕ}

lemma Star.iso (h : Star z k y) (hz : Spike z w) (a) : ‖post k y a‖ = ‖a‖ :=
  h.toSwings.post_norm hz k (by rw [h.lock]) a

/-- Any two center candidates are related by precomposition. -/
lemma align (hy : Star z k y) {b : End} (hb : Star z k b) (hz : Spike z w) :
    ∃ g : End, g z = z ∧ b.comp g = y ∧
      ∀ e : End, Swings e → Swings (e.comp g) := by
  let f := RingEquiv.ofBijective _ (bijective (hb.iso hz) hz.gen hb.lock)
  let g := f.symm.toRingHom.comp (post k y)
  have eq (a) : post k b (g a) = post k y a := f.apply_symm_apply _
  have norm (a) : ‖g a‖ = ‖a‖ := by rw [← hb.iso hz, eq, hy.iso hz]
  refine ⟨g, (post k b).injective (by rw [eq, hy.lock, hb.lock]), RingHom.ext fun a =>
    (iterateFrobenius _ p k).injective (eq a), fun e he => ⟨?_, ?_⟩⟩
  · obtain ⟨_, hc, he'⟩ := he.scale
    exact ⟨_, hc, fun a => by rw [RingHom.comp_apply, he', norm]⟩
  · intro a m hm ha
    have : g a = a := (post k b).injective (by
      rw [eq, hy.finite k a m hm ha, hb.finite k a m hm ha])
    rw [RingHom.comp_apply, this, he.fix a m hm ha]

variable {S : Set (Cp p)} {T : Tower (Cp p) S}

lemma move (hz : Spike z w) (k : ℕ) (ht : T.Moves)
    {u : T.X → C♭} (hu : T.TiltFn u) (hi : T.TiltFn u⁻¹)
    (hn : ∀ x, u x ≠ 0) {l : ℝ} (hl : 0 < l) (hd : ∀ x, Deep p (u x) l) :
    ∃ f : T.X → (End), (∀ a, T.TiltFn (fun x => f x a)) ∧
      (∀ x, Swings (f x)) ∧ ∀ x, post k (f x) z = u x := by
  let v (x : T.X) := (iterateFrobeniusEquiv C♭ p k).symm (u x)
  have eq (x) : v x ^ p ^ k = u x := (iterateFrobeniusEquiv C♭ p k).apply_symm_apply _
  have pv := pow_pos (Fact.out : p.Prime).pos k
  have hv (x) : v x ≠ 0 := by
    intro h
    exact hn x (by rw [← eq, h, zero_pow pv.ne'])
  choose d hdep using fun x => exists_depth p (hv x)
  have ha (x) : ‖v x‖ = ‖z‖ ^ (d x / w) := by
    rw [(hdep x).norm_eq, hz.depth.norm_eq, pRad, pRad,
      ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul, mul_div_cancel₀ _ hz.pos.ne']
  have : (0 : ℝ) < (p ^ k : ℕ) := by exact_mod_cast pv
  have bd (x) : l / (p ^ k : ℕ) / w ≤ d x / w := by
    rw [div_le_div_iff_of_pos_right hz.pos, div_le_iff₀ this, mul_comm]
    exact (hd x).le (eq x ▸ ((hdep x).pow _).shallow)
  have pos := div_pos (div_pos hl this) hz.pos
  have hv₁ : T.TiltFn v := .of_pow k (hu.congr (fun x => (eq x).symm))
  have hv₂ : T.TiltFn v⁻¹ := .of_pow k (hi.congr (fun x => by simp [inv_pow, eq]))
  obtain ⟨f, hf, hs, hc, he⟩ := ht hz.depth.shallow.norm_pos hz.lt hz.gen hv₁ hv₂
    (c := fun x => d x / w) ⟨_, pos, bd⟩ ha
  refine ⟨f, hf, fun x => ⟨⟨_, pos.trans_le (bd x), hs x⟩,
    fun _ _ h => hc x _ _ (one_lt_pow₀ (Fact.out : p.Prime).one_lt h.ne')⟩, fun x => ?_⟩
  change f x z ^ _ = _
  rw [he, eq]

lemma star [MoveAPI] (hz : Spike z w) (k : ℕ) : ∃ y, Star z k y := by
  obtain ⟨T, _, ht⟩ := MoveAPI.region (S := {(1 : Cp p)}) isClosed_singleton
    zero_lt_one (R := 1) (by simp)
  obtain ⟨x, _⟩ := T.proj_range.ge (Set.mem_singleton _)
  obtain ⟨f, _, hs, he⟩ := move hz k ht (.const z) (.const _)
    (fun _ => hz.depth.shallow.ne_zero) hz.pos (fun _ => hz.depth.deep)
  exact ⟨_, hs x, he x⟩

lemma coordinate (ht : T.Coord) (c : T.X) {a : C♭} (ha : a.sharp ≠ 0)
    (hc : T.proj c = a.sharp) :
    ∃ u : T.X → C♭, T.TiltFn u ∧ T.TiltFn u⁻¹ ∧ u c = a ∧ ∀ x, (u x).sharp = T.proj x := by
  obtain ⟨b, hb, hb', he⟩ := ht
  have hn : b c ≠ 0 := by
    intro h
    exact ha (by rw [← hc, ← he, h, map_zero])
  refine ⟨_, (TiltFn.const (a / b c)).mul hb, ?_, div_mul_cancel₀ _ hn, fun x => ?_⟩
  · exact ((TiltFn.const (a / b c)⁻¹).mul hb').congr fun x => (mul_inv ..).symm
  · rw [map_mul, map_div₀, he, he, hc, div_self ha, one_mul]

lemma post_more (j r) (y : End) (z) :
    post (j + r) y z = post j y z ^ p ^ r := by
  change y z ^ _ = (y z ^ _) ^ _
  rw [pow_add, pow_mul]

lemma at_center (hz : Spike z w) (j r) (hy : Star z (j + r) y) :
    Depth p (post j y z).sharp (w / (p ^ r : ℕ)) := by
  have hn := (map_ne_zero (post j y)).mpr hz.depth.shallow.ne_zero
  obtain ⟨d, hd⟩ := exists_depth p hn
  have eq := (hd.pow (p ^ r)).unique (by rw [← post_more, hy.lock]; exact hz.depth)
  have : (0 : ℝ) < (p ^ r : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
  rw [← eq, mul_div_cancel_left₀ _ this.ne']
  exact hd.of_norm_eq (Tilt.norm_sharp _)

/-- A Jensen drift with prescribed center and high terminal sharp precision. -/
lemma drift [GaussResults] [MoveAPI] (hz : Spike z w) (j r) (hy : Star z (j + r) y)
    {H : ℕ} (hH : w < H) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hs : η * (H + 1) < w / (p ^ r : ℕ)) :
    ∃ (d : Drift p) (c : d.T.X) (U : Set d.T.X),
      d.y c = y ∧ (∀ a, d.T.TiltFn (fun x => d.y x a)) ∧
      IsCompact U ∧ d.T.HasJensen c U η ∧
      ∀ x ∈ U, (∀ a, ‖d.twist x j a‖ = ‖a‖) ∧
        Deep p ((d.twist x j z).sharp - z.sharp) H := by
  have hp : (1 : ℝ) ≤ (p ^ r : ℕ) := by
    exact_mod_cast (show 1 ≤ p ^ r from pow_pos (Fact.out : p.Prime).pos r)
  have hπ : Depth p z.sharp w := hz.depth.of_norm_eq (Tilt.norm_sharp _)
  obtain ⟨l, L, hl, hl', hL, hj⟩ := exists_annulus_jensen hπ
    (div_pos hz.pos (zero_lt_one.trans_le hp))
    (div_le_self hz.pos.le hp) hH hη hs
  let S := {z : Cp p | Deep p z l ∧ Shallow p z L}
  have cl : IsClosed S := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨T, coord, moves⟩ := MoveAPI.region cl (pRad_pos p L)
    (R := pRad p l) (fun _ h => ⟨h.2, h.1⟩)
  have center := at_center hz _ _ hy
  obtain ⟨c, hc⟩ := T.proj_range.ge ⟨center.deep.mono hl', center.shallow.mono hL⟩
  obtain ⟨U, comp, near, jen⟩ := hj T c (hc ▸ center)
  obtain ⟨u, hu, hi, he, sharp⟩ := coordinate coord c center.shallow.ne_zero hc
  have norm (x) : ‖u x‖ = ‖T.proj x‖ := by rw [← sharp, Tilt.norm_sharp]
  obtain ⟨f, analytic, swing, at_z⟩ := move hz j moves hu hi (fun x => norm_pos_iff.mp
    ((norm x).symm ▸ (T.projects x).2.norm_pos)) hl
    (fun x => (norm x).trans_le (T.projects x).1)
  have star : Star z (j + r) (f c) := ⟨swing c, by
    rw [post_more, at_z, he, ← post_more, hy.lock]⟩
  obtain ⟨g, hg, halign, comp_swing⟩ := align hy star hz
  let d : Drift p := {
    S := S
    T := T
    y x := (f x).comp g
    int x := (comp_swing _ (swing x)).int
    fixed x := (comp_swing _ (swing x)).fix
    analytic a _ := (analytic (g a)).sharp
  }
  refine ⟨d, c, U, halign, fun a => analytic (g a), comp, jen, fun x hx => ?_⟩
  have eq : (d.twist x j z).sharp = T.proj x := by
    change (post j (f x) (g z)).sharp = _
    rw [hg, at_z, sharp]
  have hnear : Deep p ((d.twist x j z).sharp - z.sharp) H := by
    rw [eq]
    exact (near x hx).deep
  refine ⟨(comp_swing _ (swing x)).post_norm hz j ?_, hnear⟩
  change ‖d.twist x j z‖ = _
  rw [← Tilt.norm_sharp, (hπ.of_sub hnear hH).norm_eq, hz.depth.norm_eq]

end Swing

open Swing

public theorem arenaAPI [GaussResults] [MoveAPI] (poles : PoleAPI) : ArenaAPI := by
  intro P
  obtain ⟨z, K, hz⟩ := poles P
  refine ⟨z, K, hz.depth, hz.fixed, fun H k hH => ?_⟩
  have he : (1 : ℝ) ≤ P.ram := by exact_mod_cast (show 1 ≤ P.ram from P.ram_pos)
  have he0 := zero_lt_one.trans_le he
  have spike : Spike z (1 / P.ram) := ⟨hz.generates, hz.depth, by positivity⟩
  obtain ⟨y, hy⟩ := star spike (P.f * k)
  obtain ⟨g, hc, hdeg, _⟩ := hz.realize H k hH _ (hy.iso spike) (hy.finite _) (by
    rw [hy.lock, sub_self]
    exact deep_zero)
  refine ⟨y, g, fun j n hj hn => ?_⟩
  have hQ : 0 < P.Q := zero_lt_one.trans (one_lt_resCard _)
  have hn1 : 1 < n := lt_of_le_of_lt
    (show 0 < _ from mul_pos (mul_pos P.ram_pos (Nat.succ_pos H)) (pow_pos hQ _)) hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hn0 := zero_lt_one.trans hn'
  have hH' : 1 / (P.ram : ℝ) < H := (div_le_self zero_le_one he).trans_lt
    (by exact_mod_cast hz.big.trans_lt hH)
  let r := P.f * (k - j)
  have pij : P.f * j + r = P.f * k := by unfold r; rw [← mul_add, Nat.add_sub_of_le hj]
  have hs : (n : ℝ)⁻¹ * (H + 1) < 1 / P.ram / (P.p ^ r : ℕ) := by
    have hp : (0 : ℝ) < (P.Q ^ (k - j) : ℕ) := by exact_mod_cast pow_pos hQ _
    unfold r
    rw [pow_mul, ← P.q_eq, lt_div_iff₀ hp, lt_div_iff₀ he0, mul_assoc, mul_assoc,
      inv_mul_lt_iff₀ hn0, mul_one, ← mul_assoc, mul_comm _ (P.ram : ℝ), ← mul_assoc]
    exact_mod_cast hn
  obtain ⟨d, c, U, heq, ana, comp, jen, term⟩ := drift spike (P.f * j) r (pij ▸ hy)
    hH' ⟨inv_pos.mpr hn0, inv_lt_one_of_one_lt₀ hn'⟩ hs
  choose i close deg tilt using fun x : U =>
    hz.realize H j hH _ (term _ x.prop).1 (d.finiteFrob _ _) (term _ x.prop).2
  have center : d.twist c (P.f * k) = post (P.f * k) y := by rw [← heq]; rfl
  let t : d.Trial := {
    c := c
    U := U
    denom := n
    denom_ge := hn1
    compact := comp
    jensen := jen
    contact := H
    contact_pos := spike.pos.trans hH'
    dc := P.f * k
    dt := P.f * j
    gc := P.base.galMap g
    gt x := P.base.galMap (i x)
    match_c := ⟨center ▸ hy.iso spike, center ▸ hc⟩
    match_t x := ⟨(term _ x.prop).1, close x⟩
  }
  exact ⟨⟨d, t, i, g⟩,
    ⟨ana, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, deg, hdeg, fun x {_} => tilt x _⟩,
    heq, rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
