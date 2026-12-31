module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Oath
public import OAI.NumberTheory.Langlands.LatticeModifications.GeoBond


/-! # Invoice

Redeem a geometric note (e.g., a well or a mosaic coupon) at the unary ordinary court.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall AG

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {D : Diadem g}

namespace Rise

/-- Geometric width of an ordinary pigment. -/
def cloth (g : Rise l Unit) : (S.clock.Pigment → ℝ) →ₗ[ℝ] (g.shape g.base).Panel → ℝ :=
  (g.width g.base).toLinearMap.comp (g.sumPair.comp (g.split.comp g.one.toLinearMap))

lemma cloth_apply (x j) :
    g.cloth x j = S.clock.span (S.clock.bleed x) (g.panel g.base j).2 :=
  g.sumPair_split _ _

lemma valid_cloth (o : g.Ordinary)
    {x} (b : S.clock.Bold p (g.y ()).order x) :
    (g.shape g.base).ValidWidth (g.cloth x) := by
  have h (w) : g.Prism () true w → g.Prism () false w := by
    let y := g.y ()
    let a : S.QuakeShape :=
      ⟨fun _ => y.order false,y.step,y.rank_one,fun _ => y.nodup false,fun _ => y.mem false⟩
    have e : g.y () = a := FieldSetup.QuakeShape.ext
      (funext (fun | false => rfl | true => (o ()).symm)) rfl
    unfold Prism; rw [e]; exact id
  rintro ⟨⟩
  change g.Prism () false (g.pane false x + g.pane true x)
  obtain ⟨q,d,r⟩ := g.pane_bold () x b
  cases d with
  | false => exact r.add' ((q true).imp_right (h _))
  | true => rw [add_comm]; exact (h _ r).add' (q false)


/-- Clearance region. -/
def Region (g : Rise l Unit) (κ : ℝ) (x : S.clock.Pigment → ℝ) (y : ℝ) : Prop :=
  S.clock.Bold p (g.y ()).order x ∧ (g.shape g.base).Backs κ (g.cloth x) y

lemma region_compact (o : g.Ordinary) (κ : ℝ) {K} (hc : IsCompact K)
    (b : ∀ x ∈ K, S.clock.Bold p (g.y ()).order x) :
    ∃ a > 0, ∀ x ∈ K, ∀ y ∈ Set.Icc 0 a, g.Region κ x y := by
  have hc' := hc.image g.cloth.continuous_of_finiteDimensional
  obtain ⟨a,ha,h⟩ := Shape.Backs.compact κ hc'
    (by rintro _ ⟨x,hx,rfl⟩; exact valid_cloth o (b _ hx))
  exact ⟨a,ha,fun x hx y hy => ⟨b _ hx,h _ ⟨x,hx,rfl⟩ _ hy⟩⟩

end Rise
namespace Crown

variable (k : Crown D) {X : D.Rig} {e : VDivR X.farm.param}

lemma price_cloth (o : g.Ordinary) (h : k.on X) (x) :
    k.price X h (g.split (g.one x)) = X.farm.hrz (g.cloth x) := by
  unfold price
  rw [Rise.Dye.price_def, (k.valid X h).zero o, LinearMap.zero_apply,map_zero,add_zero]
  rfl

lemma note_geoBond (o : g.Ordinary) {d κ G} (h : k.on X)
    (v : X.farm.Note D.A.depth (k.crop X) d κ G e) :
    GeoBond k.province.O (g.Region κ) d (fun x => G (g.cloth x)) (k.fee X h e) := by
  have pos := D.A.positive
  obtain ⟨s⟩ := (k.day X).rows
  have he : e.Effective := s.effective (fun i => nonneg_of_mul_nonneg_right (v.bounds _).1 pos)
  refine ⟨v.pos, ?_, k.fee_mem X h e, ?_, ?_, fun _ => v.continuous _⟩
  · intro x
    have c : ((d/D.A.depth) • VDivR.scalar _ - e).Effective := by
      apply s.effective
      intro i
      change 0 ≤ (s.row i).eval _
      rw [map_sub, map_smul, Parameter.Touch.eval_scalar, smul_eq_mul,mul_one]
      exact sub_nonneg.mpr ((le_div_iff₀' pos).mpr (v.bounds _).2)
    have a := x.gauge (k.row X h)
    refine ⟨a.nonneg he, ?_⟩
    let f : VDivR X.farm.param →ₗ[ℝ] ℝ := x.eval (k.row X h)
    have b : 0 ≤ f ((d/D.A.depth) • VDivR.scalar _ - e) := a.nonneg c
    have sc : f (VDivR.scalar _) = D.A.depth := a.scalar
    rw [map_sub,map_smul,sc,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at b
    exact sub_nonneg.mp b
  · rintro x y ⟨b,w⟩
    exact ⟨g.bright_split _ (fun _ => b),
      ((k.valid_fee g.one X h e).mpr he).smul w.1,
      (k.weak g.one ..).mpr ⟨X,h,y • e,map_smul ..,by
        rw [price_cloth k o,map_smul]
        exact w.fund (fun _ => k.epoch.body.width X.cell) v.aperture v.fund⟩⟩
  · intro x y
    rw [← map_smul, k.pay g.one, price_cloth k o]
    exact v.pay _ _
end Crown
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crown
open Wall AG

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} (k : Crown D)
  (m : Brocade (g.shape g.base)) (c : m.Seal D.A.D) (n : ℕ+)

def Issues (U : Set D.A.D.Stone) (f : k.province.O.Fee) : Prop :=
  ∃ X h e, m.Prices c n U X e ∧ k.fee X h e = f

open Classical in
def coupon (U : Set D.A.D.Stone) : k.province.O.Fee :=
  if h : ∃ f, k.Issues m c n U f then h.choose else 0

variable {m c n} {U V : Set D.A.D.Stone}

lemma coupon_eq (t : m.Trade D.A c n)
    {X : D.Rig} (h : k.on X) {e} (pr : m.Prices c n U X e) :
    k.coupon m c n U = k.fee X h e := by
  let b : ∃ f, k.Issues m c n U f := ⟨_,X,h,e,pr,rfl⟩
  obtain ⟨Y,i,f,p,a⟩ := b.choose_spec
  obtain ⟨Z,⟨s⟩,⟨u⟩⟩ := k.epoch.armed.upper X Y
  have j := k.up h (show X ≤ Z from ⟨s⟩)
  rw [coupon, dite_eq_left b, ← a, ← k.fee_move s h j, ← k.fee_move u i j,
    t.unique (t.up s pr) (t.up u p)]


lemma coupon_union (o : g.Ordinary) (t : m.Trade D.A c n)
    (u : D.A.D.Coin U) (v : D.A.D.Coin V) (d : Disjoint U V) :
    k.coupon m c n (U ∪ V) = k.coupon m c n U + k.coupon m c n V := by
  obtain ⟨X,e,x⟩ := t.issue u
  obtain ⟨Y,f,y⟩ := t.issue v
  obtain ⟨Z,⟨a⟩,⟨b⟩⟩ := k.epoch.armed.upper X Y
  have h := k.ordinary o Z
  rw [k.coupon_eq t h (t.up a x), k.coupon_eq t h (t.up b y),
    k.coupon_eq t h (t.union (t.up a x) (t.up b y) d), map_add]

lemma coupon_read (o : g.Ordinary) (t : m.Trade D.A c n)
    (u : D.A.D.Coin U) {z : g.Tags} (hz : D.Fits z)
    (σ) (s : ∀ j, (g.scene g.base z).tag j = σ)
    (x : (g.solo z).Pair) :
    k.coupon m c n U (k.province.site _ x) =
      m.toll c (g.scene g.base z) σ s U ((n:ℕ)*D.A.depth)
        (Rise.strings g.base (fun _ => x)) (g.stone z (fun _ => x)) := by
  obtain ⟨X,e,p⟩ := t.issue u
  rw [k.coupon_eq t (k.ordinary o X) p, k.province_site, k.fee_read hz]
  exact t.read p (D.stamp.active _ _ _ _ hz) σ s _ _


lemma coupon_geoBond {r : Reservoir} (a : m.Ready r) (o : g.Ordinary)
    (w : D.A.Usable) {ν} (ha : r.accept ν k.epoch)
    (c : m.Seal D.A.D) (n : ℕ+) (u : D.A.D.Coin U) :
    GeoBond k.province.O (g.Region m.aperture) ((n:ℕ)*D.A.depth)
      (fun x y => ν (LocallyConstant.charFn ℝ u.clopen) * m.form.vol (g.cloth x,y))
      (k.coupon m c n U) := by
  have t := a.trade D.A c n w k.epoch
  obtain ⟨X,e,p⟩ := t.issue u
  rw [k.coupon_eq t (k.ordinary o X) p]
  exact k.note_geoBond o (k.ordinary o X)
    (t.note (k.crop_honest X) (k.crop_dim X) (a.prize c n w ha X) p u.clopen)

end OAI.NumberTheory.Langlands.LatticeModifications.Crown

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall MulOpposite

namespace Wall.Setting
variable {R : Roster} {D : Setting R}

lemma extend_coin {U : Set D.D} (a : U ∈ D.plaques.large) (f : Plaques.Fixed R.JBox U) :
    D.Coin (D.plaques.extend U) := by
  have h := D.plaques.clopen_extend a
  refine ⟨h, fun j hj => ?_⟩
  rw [← D.plaques.extend_preimage_diagram (h.preimage (continuous_const_smul (op j)))]
  apply congrArg
  ext x
  change op j • D.plaques.diagram x ∈ D.plaques.extend U ↔ _
  rw [← D.plaques.diagram_smul]
  change op j • x ∈ D.plaques.diagram ⁻¹' D.plaques.extend U ↔ _
  rw [D.plaques.diagram_preimage_extend a]
  exact Set.ext_iff.mp (f j hj) x

private lemma sep {U V : Set D.D} (a : U ∈ D.plaques.large) (b : V ∈ D.plaques.large)
    (d : Disjoint U V) : Disjoint (D.plaques.extend U) (D.plaques.extend V) := by
  have h := (D.plaques.clopen_extend a).inter (D.plaques.clopen_extend b)
  rw [Set.disjoint_iff_inter_eq_empty, ← D.plaques.extend_preimage_diagram h,
      Set.preimage_inter, D.plaques.diagram_preimage_extend a,
      D.plaques.diagram_preimage_extend b, d.inter_eq]
  simp [Plaques.extend]

end Wall.Setting

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {g : Rise l Unit} {D : Diadem g}


namespace Crown

variable (k : Crown D)
  {m : Brocade (g.shape g.base)} {c : m.Seal D.A.D} {n : ℕ+} {U V : Set D.A.D.D}

lemma coupon_union_d (o : g.Ordinary) (t : m.Trade D.A c n) :
    letI := D.A.D.action
    ∀ (_a : U ∈ D.A.D.plaques.large) (_b : V ∈ D.A.D.plaques.large)
    (_u : D.A.D.Coin (D.A.D.plaques.extend U))
    (_v : D.A.D.Coin (D.A.D.plaques.extend V)) (_d : Disjoint U V),
    k.coupon m c n (D.A.D.plaques.extend (U ∪ V)) =
      k.coupon m c n (D.A.D.plaques.extend U) + k.coupon m c n (D.A.D.plaques.extend V) := by
  let := D.A.D.action
  intro a b u v d
  rw [← k.coupon_union o t u v (Setting.sep a b d)]
  simp only [Plaques.extend,Set.image_union,closure_union]
end Crown

lemma Rise.region_ink (o : g.Ordinary) {K} (hc : IsCompact K)
    (b : ∀ t ∈ K, ∀ d, S.clock.Bold p (g.y ()).order (S.clock.ink d t)) :
    ∃ a > 0, ∀ κ > 0, ∀ t ∈ K, ∀ d, ∀ y ∈ Set.Icc 0 (a*κ),
      g.Region κ (S.clock.ink d t) y := by
  have hi : IsCompact (⋃ d, S.clock.ink d '' K) :=
    isCompact_iUnion (fun d => hc.image (S.clock.continuous_ink d))
  obtain ⟨a,ha,h⟩ := region_compact o 1 hi (by
    intro x hx
    obtain ⟨d,t,ht,rfl⟩ := Set.mem_iUnion.mp hx
    exact b t ht d)
  refine ⟨a,ha,?_⟩
  rintro κ hk t ht d y ⟨h₀,h₁⟩
  obtain ⟨z,-,r⟩ := h _ (Set.mem_iUnion.mpr ⟨d,t,ht,rfl⟩) (y/κ)
    ⟨div_nonneg h₀ hk.le, (div_le_iff₀ hk).mpr h₁⟩
  rw [div_one] at r
  exact ⟨z,h₀,r⟩

end OAI.NumberTheory.Langlands.LatticeModifications
