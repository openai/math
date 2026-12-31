module

public import OAI.NumberTheory.Langlands.CocycleCalculus
public import OAI.NumberTheory.Langlands.WireSys.LabelSub

/-!
# Cocycles in embeddings and subsystems
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y Z : C}
  {G : Type*} [MeasurableSpace G]
  {a : S.Label X G} {b : S.Label Y G}

namespace Emb
variable (f : S.Emb T)

@[simp] theorem label_commute {H : Type*} [MeasurableSpace H] {c : S.Label X H} :
    (f.label a).Commute (f.label c) ↔ a.Commute c :=
  Meter.commute_push_iff (by simp)

@[simp] theorem label_gaugeable {p : S.Label (X ⊗ₒ Y) G} :
    (f.label p).Gaugeable (f.label a) (f.label b) ↔ p.Gaugeable a b := by
  constructor
  · rintro ⟨ha, hb⟩
    rw [← label_cyl, label_commute] at ha
    rw [← label_lcyl, label_commute] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by rwa [← label_cyl, label_commute], by rwa [← label_lcyl, label_commute]⟩

end Emb

section Cocycle
variable [Group G] [MeasurableMul₂ G]
  {p : S.Label (X ⊗ₒ Y) G} {q : S.Label (Y ⊗ₒ Z) G} {r : S.Label (X ⊗ₒ Z) G}
  {d : S.Label (X ⊗ₒ X) G}

theorem Triangle.emb (h : S.Triangle X Y Z p q r) (f : S.Emb T) :
    T.Triangle X Y Z (f.label p) (f.label q) (f.label r) := by
  rw [Triangle, ← Emb.label_cyl12, ← Emb.label_lcyl, ← Emb.label_cyl13]
  exact Meter.HasMul.push h _

theorem Connects.emb {e : S.Label (Y ⊗ₒ Y) G} (h : S.Connects X Y d e p)
    (f : S.Emb T) :
    T.Connects X Y (f.label d) (f.label e) (f.label p) :=
  ⟨h.left.emb f, h.right.emb f⟩

theorem IsCocycle.emb (h : S.IsCocycle X d) (f : S.Emb T) :
    T.IsCocycle X (f.label d) :=
  ⟨(f.mass_eq X) ▸ h.pos, h.triangle.emb f⟩

variable [StandardBorelSpace G] [S.Complete]

namespace Emb
variable (f : S.Emb T)

@[simp] theorem label_triangle :
    T.Triangle X Y Z (f.label p) (f.label q) (f.label r) ↔ S.Triangle X Y Z p q r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.emb f⟩
  rw [Triangle, ← label_cyl12, ← label_lcyl, ← label_cyl13] at h
  exact h.of_push (by simp)

@[simp] theorem label_connects {e : S.Label (Y ⊗ₒ Y) G} :
    T.Connects X Y (f.label d) (f.label e) (f.label p) ↔ S.Connects X Y d e p :=
  ⟨fun h ↦ ⟨f.label_triangle.mp h.left, f.label_triangle.mp h.right⟩, fun h ↦ h.emb f⟩

@[simp] theorem label_isCocycle : T.IsCocycle X (f.label d) ↔ S.IsCocycle X d :=
  ⟨fun h ↦ ⟨(f.mass_eq X).symm ▸ h.pos, f.label_triangle.mp h.triangle⟩, fun h ↦ h.emb f⟩

variable [MeasurableInv G] [S.Independent]

theorem label_gauge (h : p.Gaugeable a b) :
    f.label (p.gauge a b) = (f.label p).gauge (f.label a) (f.label b) := by
  conv_rhs => rw [Meter.gauge, ← label_cyl, ← label_lcyl]
  exact h.push_gauge _

@[simp] theorem label_cross (a : S.Label X G) (b : S.Label Y G) :
    f.label (a.cross b) = (f.label a).cross (f.label b) := by
  conv_rhs => rw [Meter.cross, ← label_cyl, ← label_lcyl]
  exact Meter.push_cross ..

@[simp] theorem label_edge (a : S.Label X G) :
    f.label a.edge = (f.label a).edge :=
  f.label_cross a a

@[simp] theorem label_splits : T.Splits X (f.label d) (f.label a) ↔ S.Splits X d a := by
  rw [Splits, Splits, ← label_edge, label_inj]

end Emb

variable [MeasurableInv G] [S.Independent]

theorem Splits.emb (h : S.Splits X d a) (f : S.Emb T) :
    T.Splits X (f.label d) (f.label a) :=
  f.label_splits.mpr h

theorem CanSplit.emb (h : S.CanSplit X d) (f : S.Emb T) : T.CanSplit X (f.label d) :=
  let ⟨_, ha⟩ := h
  ⟨_, ha.emb f⟩

end Cocycle

namespace Sub
variable {U : S.Sub} {H : Type*} [MeasurableSpace H] {m : S.Label X H}

private theorem closed [U.sys.Complete] : IsClosed {x : S.pred X | U.mem x} := by
  have he : {x : S.pred X | U.mem x} = Set.range (fun x : U.sys.pred X ↦ U.incl x) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩
  rw [he]
  exact (isometry_iff_dist_eq.mpr U.incl.dist_app).isClosedEmbedding.isClosed_range

theorem hasLabel_of_generateFrom [U.sys.Complete] {D : Set (Set G)}
    (hD : MeasurableSpace.generateFrom D = ‹MeasurableSpace G›)
    (h : ∀ d ∈ D, U.mem (a.cell d) ∧ U.mem (a.cell dᶜ)) :
    U.HasLabel a :=
  a.all_cell_of_generateFrom hD _ closed U.bot U.top U.sup U.inf h

theorem HasLabel.prod [U.sys.Complete]
    (ha : U.HasLabel a) (hm : U.HasLabel m) (h : a.Joint m) :
    U.HasLabel (a.prod m) := by
  apply hasLabel_of_generateFrom Meter.generateFrom_prod_cylinders
  rintro _ (⟨s, hs, rfl⟩|⟨s, hs, rfl⟩)
  · rw [← h.left.cell_eq hs, ← Set.preimage_compl, ← h.left.cell_eq hs.compl]
    exact ⟨ha _, ha _⟩
  · rw [← h.right.cell_eq hs, ← Set.preimage_compl, ← h.right.cell_eq hs.compl]
    exact ⟨hm _, hm _⟩

namespace HasLabel
variable [Group G]

theorem inv [MeasurableInv G] (ha : U.HasLabel a) : U.HasLabel a⁻¹ :=
  ha.map _ _

variable [MeasurableMul₂ G]

theorem shift (ha : U.HasLabel a) (g : G) : U.HasLabel (a.shift g) :=
  ha.map _ _

variable [U.sys.Complete] {u v : S.Label X G}

theorem mul (ha : U.HasLabel a) (hu : U.HasLabel u) (h : a.Joint u) :
    U.HasLabel (a * u) :=
  (ha.prod hu h).map _ _

theorem hasMul (ha : U.HasLabel a) (hu : U.HasLabel u) (h : a.HasMul u v) :
    U.HasLabel v :=
  h.eq ▸ ha.mul hu h.joint

variable [MeasurableInv G] [StandardBorelSpace G] [S.Complete] [S.Independent]

theorem cross (ha : U.HasLabel a) (hb : U.HasLabel b) : U.HasLabel (a.cross b) :=
  (ha.cyl Y).hasMul (hb.lcyl X).inv (a.hasMul_cross b)

theorem edge (ha : U.HasLabel a) : U.HasLabel a.edge :=
  ha.cross ha

end HasLabel

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
  [S.Complete] [S.Independent] [U.sys.Complete]

theorem canSplit_iff_of_splits {p : U.sys.Label (X ⊗ₒ X) G}
    (ha : S.Splits X (U.incl.label p) a) (hX : 0 < S.mass X) :
    U.sys.CanSplit X p ↔ U.HasLabel a := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, rfl⟩ := (hu.emb U.incl).exists_shift ha hX
    exact (hasLabel_incl u).shift _
  · intro h
    obtain ⟨u, rfl⟩ := h.exists_lift
    exact ⟨u, U.incl.label_splits.mp ha⟩

end Sub
end OAI.NumberTheory.Langlands.WireSys
