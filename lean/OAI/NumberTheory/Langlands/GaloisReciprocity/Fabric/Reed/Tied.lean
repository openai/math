module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Trail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Form
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Two trails together
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} {A : T.Atlas} [Loft A]
  (r s : Reed A) (c : Backdrop T) {X : B.R.N}

open _root_.MeasureTheory Filter Topology

abbrev Script (c : Backdrop T) (A : T.Atlas) (X : B.R.N) := (c.seat A).Ink (B.R.ofN X)

structure Tied (G : (duo T).Sub) (p : Profile c.sky.G)
    (x : r.Pan X) (y : s.Pan X) (u v : Script c A X) : Prop where
  ne : r.y ≠ s.y
  kin : r.Kin s c.q G x y
  left : r.Trail c p x u
  right : s.Trail c p.dual y v

def Knot (G : (duo T).Sub) (p : Profile c.sky.G) (u v : Script c A X) : Prop :=
  ∃ x y, r.Tied s c G p x y u v

variable {r s c} {G : (duo T).Sub} {p p' : Profile c.sky.G}
  {x x' : r.Pan X} {y y' : s.Pan X} {u u' v v' : Script c A X}

omit [Loft A] in
theorem turn_inflate (h : r.y ≠ s.y) (p : Profile c.sky.G) :
    r.turn s (inflate c.q p) = inflate c.q p.dual := by
  rw [turn, ite_eq_right h, inflate_dual]

namespace Tied

theorem symm (h : r.Tied s c G p x y u v) :
    s.Tied r c G p.dual y x v u :=
  ⟨h.ne.symm, h.kin.symm, h.right, by rw [Profile.dual_dual]; exact h.left⟩

theorem paired (h : r.Tied s c G p x y u v) :
    r.Paired s c.q G (inflate c.q p) x y :=
  ⟨h.kin, native _ _, h.left.fits.le, by rw [turn_inflate h.ne]; exact h.right.fits.le⟩

variable [House T] [r.Valid] [s.Valid]

theorem sup (h : r.Tied s c G p x y u v) (k : r.Tied s c G p x' y' u' v') :
    r.Tied s c G p (x ⊔ x') (y ⊔ y') (u ⊓ u') (v ⊓ v') :=
  ⟨h.ne, h.kin.sup k.kin, h.left.sup k.left, h.right.sup k.right⟩

theorem inf (h : r.Tied s c G p x y u v) (k : r.Tied s c G p x' y' u' v') :
    r.Tied s c G p (x ⊓ x') (y ⊓ y') (u ⊔ u') (v ⊔ v') :=
  ⟨h.ne, h.kin.inf k.kin, h.left.inf k.left, h.right.inf k.right⟩

variable [c.Valid]

theorem exists_ink (ne : r.y ≠ s.y) (hk : r.Paired s c.q G (inflate c.q p) x y) :
    ∃ u v, r.Tied s c G p x y u v := by
  have hy := hk.symm.fits
  rw [turn_inflate ne] at hy
  obtain ⟨u,hu⟩ := Trail.exists_ink hk.fits
  obtain ⟨v,hv⟩ := Trail.exists_ink hy
  exact ⟨u,v, ne,hk.kin,hu,hv⟩

theorem into (h : r.Tied s c G p x y u v) (m : p.toFun ≤ᵐ[c.sky.κ] p') :
    r.Tied s c G p' x y
      ((c.seat A).resize _ p' u) ((c.seat A).resize _ p'.dual v) :=
  ⟨h.ne, h.kin, h.left.into m, h.right.into ((Side.high.form_ae_le ..).mpr m)⟩

theorem crop (h : r.Tied s c G p x y u v) (m : p'.toFun ≤ᵐ[c.sky.κ] p) :
    r.Tied s c G p' (x ⊔ r.letter c p' X) (y ⊔ s.letter c p'.dual X)
      ((c.seat A).crop _ p' u) ((c.seat A).crop _ p'.dual v) := by
  have k := paired_slot r s G (native c.q p') X
  rw [turn_inflate h.ne] at k
  exact ⟨h.ne, h.kin.sup k.kin, h.left.crop m, h.right.crop ((Side.high.form_ae_le ..).mpr m)⟩

theorem dual_mass (h : r.Tied s c G p x y u v) :
    ((c.seat A).occ _ p.dual v).mass = ((c.seat A).occ _ p u).moment := by
  have F := (facts c A).toReadLaw
  refine (Side.low.mass_congr h.right.occ_eq).trans
    (Eq.trans ?_ (Side.high.mass_congr h.left.occ_eq).symm)
  change (s.occ _ _ _).mass = (r.occ _ _ _).moment
  rw [s.mass_occ c F h.right.fits,r.moment_occ c F h.left.fits,Parity.eq h.paired,
    balance, ite_eq_right h.ne]

theorem dual_occ (h : r.Tied s c G p x y u v) :
    ((c.seat A).occ _ p.dual v).toFun =ᵐ[c.sky.κ] ((c.seat A).occ _ p u).dual := by
  have F := facts c A
  have mask {p : Profile c.sky.G} {u : Script c A X} (hu : (c.seat A).Read _ p u)
      {I} (hi : MeasurableSet I) :
      ((c.seat A).occ _ (p.restrict hi) ((c.seat A).crop _ (p.restrict hi) u)).toFun
        =ᵐ[c.sky.κ] ((c.seat A).occ _ p u).restrict hi := by
    filter_upwards [F.occ_crop hu (p.restrict hi),
      F.occ_support (F.crop hu (p.restrict hi)).read] with z h1 h2
    rw [Profile.coe_restrict]
    by_cases a : z ∈ I
    · rw [Set.indicator_of_mem a]
      exact h1 (by simp [a])
    · rw [Set.indicator_of_notMem a]
      exact h2 (by simp [a])
  apply Seat.ae_eq_of_masks
  intro I hi
  have j := hi.preimage (measurable_inv (G := TimeGroup c.sky.G))
  have D (f : Profile c.sky.G) : (f.restrict j).dual = f.dual.restrict hi := by
    ext z
    by_cases a : z ∈ I <;> simp [Profile.dual_apply, Set.indicator, a]
  rw [← D, Profile.mass_dual]
  have m : (p.restrict j).toFun ≤ᵐ[c.sky.κ] p := by
    rw [Profile.coe_restrict]
    apply Eventually.of_forall
    intro z
    unfold Set.indicator
    split
    · exact le_rfl
    · exact p.nonneg _
  have e := (h.crop m).dual_mass
  rw [D] at e
  exact ((Side.low.mass_congr (mask h.right.normal.read hi)).symm.trans e).trans
    (Side.high.mass_congr (mask h.left.normal.read j))

end Tied

variable [House T] [c.Valid] [r.Valid] [s.Valid]

theorem Knot.limit {a : ℕ → Script c A X}
    (ha : ∀ n, ∃ v, r.Knot s c G p (a n) v)
    (hu : (c.seat A).Normal _ p u) (l : ∀ w, Tendsto (fun n => a n w) atTop (𝓝 (u w))) :
    ∃ v, r.Knot s c G p u v := by
  choose v x y h using ha
  have hn := (h 0).ne
  obtain ⟨x₀,hx,lx⟩ := Trail.limit (fun n => (h n).left) hu (lt_add_one _) (l _)
  obtain ⟨y₀,k,_⟩ := Paired.limit (fun n => (h n).paired) lx
  have f := k.symm.fits
  rw [turn_inflate hn] at f
  obtain ⟨v₀,hv⟩ := Trail.exists_ink f
  exact ⟨v₀,x₀,y₀,hn,k.kin,hx,hv⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
