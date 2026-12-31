module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.OpalPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.Plash

/-!
# Carrying Opals on licensed era moves

Given horizontal source and destination costumes, the Opal
criterion on an era of passive routes is just: they thread
the Opal coordinates at almost every angle. Then Done upgrades
this to twinkles (and matching columns) at every admitted record
of the moving calendar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (h : Hallway M g)

abbrev narrow (w : J → Look M Y) (o : J → B.Opals S Y) : XP.Narrow (h.years w) :=
  fun j => ((o j).treasury h.shop (w j).y).torch (w j).v

/-- Passive Opal criterion along a route. -/
def Threads (b : U.Branch V) (p : Route I J X Y) (o : I → B.Opals S X)
    (q : J → B.Opals S Y) : Prop :=
  ∀ᶠ i in U.f, (o i).Through (facet (b.over i) (p i)) q

lemma Threads.of_exact {b : U.Branch V} {p : Route I J X Y}
    {o : I → B.Opals S X} {q : J → B.Opals S Y}
    (h : ∀ᶠ j in V.f, ∀ c w, (p (b.base j) j).sp (o (b.base j) c w) = q j c w) :
    Threads b p o q :=
  (b.eventually_iff.mp h).mono fun i hi c w =>
    (tendsto_const_nhds (x := (0 : ℝ))).congr' ((hi.and (b.back i)).mono fun _ e =>
      (dist_eq_zero.mpr (e.2 ▸ e.1 c w)).symm)

lemma Threads.visit (b : U.Branch V) (e : X.Emb Y) (o : I → B.Opals S X) :
    Threads b (fun _ _ => e.spec) o (fun j => (o (b.base j)).visit e) :=
  of_exact (Eventually.of_forall fun _ _ _ => rfl)

variable [Reamp.{0}] [Serre.Available.{0}]
variable {h} {d : RankDress X.op M} {w : J → Look M Y}

variable {b : U.Branch V} {p : Route I J X Y}

/-- Twinkles with matching columns at every record and face. -/
theorem Done.glitter [RankQuotients.{0}] (e : h.Done d b w p)
    (off : h.shop.Official) (cd : (h.look d).y.Conductive)
    (cy : ∀ᶠ j in V.f, (w j).y.Conductive)
    {o : I → B.Opals S X} {q : J → B.Opals S Y}
    (z : Threads b p o q) (f : Supply.Face) (m n) :
    XP.Twinkles (h.shift d b w p).calendar f
      (h.narrow (fun _ => h.look d) o) (h.narrow w q) m n ∧
    XP.Plashes (h.shift d b w p).calendar f
      (h.narrow (fun _ => h.look d) o) (h.narrow w q) m n := by
  apply eventually_and.mp
  filter_upwards [e, z, b.eventually_iff.mp cy] with i bake thread cond
  obtain ⟨_, src, trg⟩ := bake.warm.shine
  have target := cond.and (trg.mono fun _ t => t.toStaffed)
  have ok := Crystal.valid (RankDress.course_passive _ _ _ _ bake.crystal)
  have covers : Backdrop.Opals.Covers (h.tour d (b.over i) w (p i)) (facet (b.over i) (p i)) :=
    fun _ _ _ r => (RankDress.course_cursor ..).tracks (Junction.op_rel.mpr r)
  exact ⟨fun t =>
      Backdrop.Opals.twinkle off cd src.toStaffed target ok covers thread
        (bake.printed.ticket _ _ t) f,
    fun t c k A ha _ pa =>
      Backdrop.Opals.twinkle_range off cd src.toStaffed target ok covers thread
        (bake.printed.ticket _ _ t) c k A ha pa⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
