module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Downbeat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

set_option synthInstance.maxSize 4096
open Igneous Leaf
variable (E : EC.Env) {a b : Duet} (h : Adjacent a b) (t : CoupleAut E)

lemma spiral_jacket : Swaps (spiral b t) (jacket E) (jacket E) := by
  apply spiral_relays
  standardize; intro x y
  let f := Wire.playNote b t
  have e (x) : Wire.jacket (f x) = f (Wire.jacket x) := rfl
  change Wire.jacket (f x) = Wire.jacket (f y) ↔ _
  rw [e,e,Equiv.apply_eq_iff_eq]

lemma spiral_pilot : Swaps (spiral b t) (pilot E) (pilot E) := by
  apply spiral_relays; apply sends_eq
  standardize; intro; rfl

lemma spiral_reed : Swaps (spiral b t) (reed E h) (reed E h) := by
  apply spiral_relays; apply sends_eq
  standardize; intro x
  have e : Wire.note a (Wire.playNote b t x) = Wire.note a x :=
    funext fun j => Wire.warp_out _ _ _ (Wire.a_out h j)
  change Wire.reed h (Wire.playNote b t x) = _
  simp only [Wire.reed, e]

end OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Printer]
variable [z.Weld] [z.Airtime]
set_option linter.unusedSectionVars false
variable {a b : Duet} (h : Adjacent a b)

/-- Pull part of climb, to be estimated with coupons and spectral calibration. -/
def haul (s : Slot) (h : Adjacent a b) (f : Foot) (u v : ℝˢ) :=
  (z.thrust s b (dst f) v)⁻¹ * (z.pulley s h f * z.thrust s a (src f) u)

variable (l)

lemma climb_haul (f u v x) :
    z.climb l h f u v x =
      z.haul s h f u v x + z.poolPilot l + z.poolReed l h + z.poolJacket l := by
  have st := z.sticker_thrust l b (dst f) v
  have p := st.ray (l:=l) fun _ _ => spiral_pilot _ _
  have r := st.ray (l:=l) fun _ _ => spiral_reed _ h _
  have j := st.back (l:=l) fun _ _ => spiral_jacket _ _
  rw [climb,ratchet]
  apply (z.thrust s b (dst f) v).bijective.1
  rw [Arena.Obj.Iso.apply_inv_apply,Arena.Obj.Iso.map_add,Arena.Obj.Iso.map_add,Arena.Obj.Iso.map_add,
    poolPilot,poolReed,poolJacket,p,r,j,haul,Arena.Obj.Iso.mul_apply,Arena.Obj.Iso.apply_inv_apply]
  rfl
lemma pool_note_shelve {r : Row} {i : Harp.Note z.E} (n : SingleRow r i)
    {y : z.Z.Pt} (e : z.Exposed l y) (t : z.Shelves r y) (x) :
    (z.poolHarp s).note i (x + z.onto l y) ≤ (z.poolHarp s).note i x := by
  have w : z.driveActor (play (noteLine i)) y = y := t i n
  rw [z.pool_note_apply,z.pool_note_apply,Arena.Obj.Iso.map_add,
    ← e.onto_drive (varnish_noteLine i), w]
  simpa using Pt.owe_add (z.poolAct s (play (noteLine i)) x) x
    (z.onto l y) (z.onto l y) (-gS.res (offset i)) 0

lemma ratline (f u v x d m) {k} (sp : Harp.Sparse k) :
    (z.poolHarp s).band sp.audible ((flare b d m).score z.E) (z.climb l h f u v x) ≤
      (z.poolHarp s).band sp.audible ((flare b d m).score z.E) (z.haul s h f u v x) := by
  rw [z.climb_haul]
  apply Instrument.loss_mono
  intro i hi
  obtain ⟨r,g,n⟩ := (flare b d m).score_uses z.E k i hi
  have away : Away a r := by
    simp [flare] at g
    rcases g with rfl|rfl <;> exact fun _ => h.ne _ _
  refine (z.pool_note_shelve l n (z.exposed_back l _) (z.shelves_back (jacket_stow ..)) _).trans ?_
  refine (z.pool_note_shelve l n (z.exposed_ray l _) (z.shelves_ray (reed_stow _ _ away)) _).trans ?_
  exact z.pool_note_shelve l n (z.exposed_ray l _) (z.shelves_ray (pilot_stow ..)) _

/-- Mask bound needed for Deck. -/
def Opaque :=
  ∀ {s} (l : Low s) {a c m p x}, z.Fired p (flare a c m) x →
    ∀ {g}, z.Veiled s a g →
      ((g (z.onto l x)).pair (z.poolPilot l)).val ≤ₐ[Q 399] 0

/-- Charge bound needed for Deck. -/
def Haulage :=
  ∀ {s} (l : Low s) {a b} (h : Adjacent a b) {f c u d v}, Tour f c u d v →
    ∀ {m p x}, z.Fired p (flare a c m) x → FreshPair p b →
      ∀ {k} (sp : Harp.Sparse k),
        (z.poolHarp s).band sp.audible ((flare b d m).score z.E)
          (z.haul s h f u v (z.onto l x)) ≤
        gS.res (z.harp.cost (flare a c m) x).val

lemma flare_room {a c m} (e : (flare a c m).OK) {u} (h : |u| ≤ expU 4095) :
    Room c u := by
  rw [flare,Tag.ok_burn,Fuel.ok_pair] at e
  exact ⟨e.1.2,h⟩

theorem ascent (mask : z.Opaque) (pull : z.Haulage) : z.Ascent where
  gap l _ _ h _ _ _ _ _ fit u v _ _ _ _ _ _ _ fresh hx hy :=
    (hy.report l).gap _ fun _ sp => (z.ratline l h _ _ _ _ _ _ sp).trans <|
      pull l h ⟨fit,flare_room hx.ok u,flare_room hy.ok v⟩ hx fresh sp
  save {s} l {a b} h f u v _ _ _ _ start x hs fa fb hx := by
    obtain ⟨recover,p⟩ := hs.repriseDeck l h f fa fb
    dsimp only
    rw [climb,← (z.thrust s b (dst f) v).d ((z.thrust s b _ v)⁻¹ _),
      Arena.Obj.Iso.apply_inv_apply,hs.thrust l fb]
    let gx := z.thrust s a (src f) u (z.onto l x)
    have eq : gx.d (z.onto l start) = (z.onto l x).d (z.onto l start) := by
      simpa only [hs.thrust l fa] using (z.thrust s a (src f) u).d (z.onto l x) (z.onto l start)
    have n := Margin.save recover p (z.pulley s h f gx)
    rw [Arena.Obj.Iso.d, eq] at n
    have m := mask l hx (z.pulley_veiled l h f u)
    rw [Arena.Obj.Iso.mul_apply] at m
    change ((z.pulley s h f gx + z.poolPilot l + z.poolReed l h + z.poolJacket l).d _).val ^ 2 + _ ≤ₐ[_] _
    unfold gx at *
    rtrop [z.poolPilot_sq l]

end OAI.NumberTheory.RankCircuits.Archive
