module

public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Measure
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Repack
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soak
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope.Static
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Measuring through movements

Our interpretation of vanishing cuts must work through
the very changes of representative used to read contact.

Also here: compatibility with ordinary pencil arrows
(at fixed vanishing order).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open Emission Supply PIT DG _root_.CategoryTheory Pair Pair.Illum Cuisine Tide Oriel
open Exchange.Borealis
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
    [Serre.Available.{0}]
    {F : Face} {a z : ℚ} {t : XP.Narrow (f.years I)} (k : Assay t U F a m z)
    {p : (f.years I).Buttons} {s : ℕ → ℕ}

/-- The movement credentials, including `Takes` on both sides
(sufficient e.g. for `Takes.battery`). -/
structure Transport (x y : Slate f U m) (α : x.Change y) : Prop where
  left : x.Takes (k.token _) (token k x)
  right : y.Takes (k.token _) (token k y)
  sends : (x.mealIso y α).hom.push (k.token _) = k.token _

namespace Transport
variable {k} {x y : Slate f U m} {α : x.Change y}

theorem passive {g : IsoA x.full y.full}
    (h : Transport k x y ((f.see U).iso g)) :
    g.hom.push (token k x) = token k y :=
  h.left.passive h.right h.sends

theorem push (h : Transport k x y α) :
    α.hom.push ((f.see U).sub (token k x)) = (f.see U).sub (token k y) := by
  apply y.solo.hom_monic.push_injective
  rw [h.right, ← h.sends, ← h.left, ← Mor.seq_push, ← Mor.seq_push]
  simp [Slate.mealIso]

theorem colength (h : Transport k x y α) :
    len _ x.full - (len _).sb (token k x) =
      len _ y.full - (len _).sb (token k y) := by
  have sc := f.scales_see U
  rw [← sc.len_eq, ← sc.len_eq y.full, ← sc.sb_eq, ← sc.sb_eq (token k y)]
  rw [← h.push, Length.sb_push_monic _ α.hom_monic, Length.iso _ α]

end Transport

variable [Db.Law] {c : Seal.Mode} {wide : Qty → Prop} {e : Spool f U}
    (Y : Bare e F m c wide)

local notation "r" => Y.focus.rootSlate

/-- Uniform credentials on our measurements and their movement to
other Eyes and to literal Pearls. -/
structure Profile : Prop where
  atEye (i : Y.Eye) (l : XP.Live F a i.w z)
      {Z} {d : Z ⟶ Y.O.seed} (w : Wh t U F a m c c Y.O.root z d) :
    Measurement k Y i d
  atPearl (w : Pearl f U m F) (l : XP.Live F a w.fare z) :
    w.slate.Takes (k.token _) (token k w.slate)
  peer {i j : Y.Eye} (l : XP.Live F a i.w z) (same : i.w = j.w)
      (g : Y.finder.Peers i j) :
    Transport k (r i) (r j) g.changeWire
  literal {i : Y.Eye} (l : XP.Live F a i.w z) (L : Literal i) :
    Transport k (r i) L.endpoint.slate ((f.see U).iso (L.wire Y.finder))

theorem profile (table : EyeYear.Table t U F a m)
    (hi : f.W.Inert) (h : Primed U p s F m) :
    Profile k Y := by
  have sw (i : Y.Eye) : Swarm (m.station U F) i.w (r i).box :=
    (Y.focus.wave h.staff i i.ok.live).swarm le_rfl
  have eye (i : Y.Eye) (l : XP.Live F a i.w z) :=
    Slate.takes_token k l e.toEcho hi (r i) (sw i)
  have pearl (w : Pearl f U m F) (l : XP.Live F a w.fare z) :=
    Slate.takes_token k l e.toEcho hi w.slate (w.wave.swarm le_rfl)
  constructor
  · intro i l _ _ w
    exact measure k Y i table hi l (sw i) w
  · exact pearl
  · intro i j l same g
    exact ⟨eye i l, eye j (by rwa [← same]), g.skates.token k l h⟩
  · intro i l L
    exact ⟨eye i l, pearl _ (by rwa [L.fare]), (L.sound Y.finder h).walk.skates.token k l h⟩

variable {k Y}

local notation "read" => Y.lens.read

/-- E.g. an ordinary pencil arrow respecting Read
will respect tokens (at the same order).
The hypothesis has the form of a `Matches` equation. -/
theorem Measurement.arrow {i j : Y.Eye}
    {Z} {d : Z ⟶ Y.O.seed}
    (mi : Measurement k Y i d) (mj : Measurement k Y j d)
    (u : Mor (Y.lens.wire i) (Y.lens.wire j))
    (b : AT (Y.focus.Γ i.p) (Y.focus.Γ j.p))
    (eqn : (read i).hom ≫ₐ b.app Y.O.seed = (f.see U).map u ≫ₐ (read j).hom) :
    u.push (token k (r i)) ≤ token k (r j) := by
  have eq : (read i).inv ≫ₐ (f.see U).map u = b.app _ ≫ₐ (read j).inv := by
    calc
      _ = (read i).inv ≫ₐ ((f.see U).map u ≫ₐ (read j).hom) ≫ₐ (read j).inv := by simp
      _ = _ := by rw [← eqn]; simp
  have sc := f.scales_see U
  apply sc.faithful_one.sub_le_sub.mp
  erw [sc.exact.sub_push, ← mi.reads, ← mj.reads,
    ← Mor.seq_push, eq, Mor.seq_push, ← Mor.range_seq, b.natural d]
  exact (read j).inv.push_mono (Mor.range_seq_le ..)

omit [Serre.Available] [Db.Law] in
private lemma at_unit {S E C : Ac.{0}} [Tensor S]
    {x : ActionA C S} {y : ActionA E S} {F : AF S E} {W : C}
    (s t : Periscope F x y W)
    (z : (ActionA.regular S).ModData y F)
    (u : Mor s.wire t.wire) (b : AT s.view t.view)
    (h : (s.go z (tUnit S)).hom ≫ₐ b.app _ =
      F.map (u ▷ₐ tUnit S) ≫ₐ (t.go z (tUnit S)).hom) :
    s.read.hom ≫ₐ b.app W = F.map u ≫ₐ t.read.hom := by
  apply (F.iso (tRUnit s.wire)).hom_isIso.cancel_left.mp
  rw [AF.iso_hom, ← Mor.seq_assoc, ← s.go_unit z, Mor.seq_assoc, b.natural,
    ← Mor.seq_assoc, h, Mor.seq_assoc, t.go_unit, ← Mor.seq_assoc, ← F.map_seq,
    tRUnit_nat, F.map_seq, Mor.seq_assoc]

/-- Equivalence of two versions of the pencil hypothesis. -/
theorem edge {i j : Y.Eye} (u : Mor (Y.lens.wire i) (Y.lens.wire j))
    (b : AT (Y.focus.Γ i.p) (Y.focus.Γ j.p)) :
    Bus.Edge (Y.hall.bus i) (Y.hall.bus j) u b ↔
      (read i).hom ≫ₐ b.app Y.O.seed = (f.see U).map u ≫ₐ (read j).hom := by
  constructor
  · intro h
    exact at_unit (Y.mount.peek Y.lens i.p i.live) (Y.mount.peek Y.lens j.p j.live) e.q u b (h _)
  · exact Y.setup.edge (i := i) (j := j) u b

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
