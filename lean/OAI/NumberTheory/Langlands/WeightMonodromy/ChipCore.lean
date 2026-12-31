module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.EN.Physical

/-!
# Horizontal action of the Witt ring

Single negative-log-radius shell of width log p. Interface
`WChip G p m s`. For all finite abelian p-groups T:
* `C.act T` acts on horizontal dual;
* `C.val T h f` gives the subobject of profile f at height h.

In particular we can restrict profile to arbitrary measurable pieces
and compute the action of Teichmüller elements exactly on them.
As in W5: in the base bank, depth d means d log p of energy,
so drop (d log p)/r in temperature at radius r; in zoom it wipes
everything if d > 0.

See `Realize` for the concrete characterization via W5 (needed
for jets and Jensen).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open EN MT Analysis.Langlands.Square
open scoped Ac

/-- Label is killed by a power of p. -/
class PPow (p : ℕ) (T : Type) [AddCommGroup T] : Prop where
  bound : ∃ n : ℕ, ∀ x : T, p^n • x = 0

namespace PPow

variable {p : ℕ} {T U : Type} [AddCommGroup T] [AddCommGroup U]

instance (p l : ℕ) : PPow p (ZMod (p^l)) := ⟨l, fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

theorem of_injective (f : T →+ U) (hf : Function.Injective f) [h : PPow p U] : PPow p T := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨n, fun x => hf (by rw [map_nsmul, hn, map_zero])⟩

theorem of_surjective (f : U →+ T) (hf : Function.Surjective f) [h : PPow p U] : PPow p T := by
  obtain ⟨n, hn⟩ := h.bound
  refine ⟨n, fun x => ?_⟩
  obtain ⟨_, rfl⟩ := hf x
  rw [← map_nsmul, hn, map_zero]

instance [h : PPow p T] [k : PPow p U] : PPow p (T × U) := by
  obtain ⟨n, hn⟩ := h.bound
  obtain ⟨m, hm⟩ := k.bound
  refine ⟨n+m, fun x => Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, pow_add, mul_comm, mul_smul, hn, smul_zero, Prod.fst_zero]
  · rw [Prod.smul_snd, pow_add, mul_smul, hm, smul_zero, Prod.snd_zero]

instance {ι : Type} [h : PPow p T] : PPow p (ι → T) := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨n, fun x => funext fun i => hn (x i)⟩

end PPow

namespace WChip

/-- The band, in negative log radius. -/
def shell (p : ℕ) (s : ℝ) := Set.Ico s (s + Real.log p)

/-- Temperature profile in the shell at height h. -/
structure Valid (p : ℕ) (s h : ℝ) (f : Image) : Prop extends Mask f (shell p s) where
  top : TopLE f (max 0 h)

/-- Log size of a label, base p. -/
def thickness (p : ℕ) (T : Type) := Real.log (Nat.card T) / Real.log p

/-- Top profile at height h. -/
def flat (p : ℕ) (s h : ℝ) : Image :=
  (Prod.snd ⁻¹' shell p s).indicator fun _ => max 0 h

end WChip

variable [Env] (G : Geo finiteKit) [Control G] [Split G]
variable (p : ℕ) [Fact p.Prime] (m : Mode) (s : ℝ)

local notation "E" => G.socket.W.eval

open Arrows.Scene.Windows WChip MeasureTheory

/-- A coherent profile-wise action at all window heights. -/
structure WChip where
  act (T : Type) [Finite T] [AddCommGroup T] [PPow p T] :
    AinfC p →+* Mor (G.socket.cell T) (G.socket.cell T)
  val (T : Type) [Finite T] [AddCommGroup T] [PPow p T] (h : ℝ) :
    Image → Sb (E h (G.socket.cell T))

  act_natural {T U : Type} [Finite T] [AddCommGroup T] [PPow p T]
      [Finite U] [AddCommGroup U] [PPow p U] (a : T →+ U) (z : AinfC p) :
    act U z ≫ₐ G.socket.castMap a = G.socket.castMap a ≫ₐ act T z

  val_zero (T : Type) [Finite T] [AddCommGroup T] [PPow p T] (h) : val T h 0 = ⊥
  val_flat (T : Type) [Finite T] [AddCommGroup T] [PPow p T] (h) : val T h (flat p s h) = ⊤
  val_mono (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f g}
      (hf : Valid p s h f) (hg : Valid p s h g) (he : f ≤ᵐ[rays] g) :
    val T h f ≤ val T h g
  val_inf (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f g}
      (hf : Valid p s h f) (hg : Valid p s h g) :
    val T h (f ⊓ g) = val T h f ⊓ val T h g
  val_sup (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f g}
      (hf : Valid p s h f) (hg : Valid p s h g) :
    val T h (f ⊔ g) = val T h f ⊔ val T h g
  len_val (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f} (hf : Valid p s h f) :
    (len G.socket.W.D).sb (val T h f) = rate G (.ofFinite T) / Real.log p * ∫ x, f x ∂rays
  drop_val (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {a b t f}
      (st : Step a b t) (hf : Valid p s a f) :
    G.socket.W.drop a b t (val T a f) = val T b (peel t f)
  stable (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f}
      (hf : Valid p s h f) (z) :
    ((E h).map (act T z)).push (val T h f) ≤ val T h f
  teich (T : Type) [Finite T] [AddCommGroup T] [PPow p T] {h f}
      (hf : Valid p s h f) (x : unitBall (Tilt p (Cp p))) {d : ℝ} (hx : Depth p x d) :
    ((E h).map (act T (WittVector.teichmuller p x))).push (val T h f) =
      val T h (spend m p d f)

  push_val_le {T U : Type} [Finite T] [AddCommGroup T] [PPow p T]
      [Finite U] [AddCommGroup U] [PPow p U] (a : T →+ U)
      {h f} (hf : Valid p s h f) :
    ((E h).map (G.socket.castMap a)).push (val U h f) ≤ val T h f
  push_val {T U : Type} [Finite T] [AddCommGroup T] [PPow p T]
      [Finite U] [AddCommGroup U] [PPow p U] (a : T →+ U)
      (ha : Function.Injective a) {h f} (hf : Valid p s h f) :
    ((E h).map (G.socket.castMap a)).push (val U h f) = val T h f
  pull_val {T U : Type} [Finite T] [AddCommGroup T] [PPow p T]
      [Finite U] [AddCommGroup U] [PPow p U] (a : T →+ U)
      (ha : Function.Surjective a) {h f} (hf : Valid p s h f) :
    ((E h).map (G.socket.castMap a)).pull (val T h f) = val U h f

namespace WChip

variable {G p m s} (C : WChip G p m s)
variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T]

def actAt (h : ℝ) :
    AinfC p →+* Mor (E h (G.socket.cell T)) (E h (G.socket.cell T)) :=
  ((E h).endHom _).comp (C.act T)

theorem actAt_apply (h : ℝ) (z) : C.actAt T h z = (E h).map (C.act T z) := rfl

theorem val_congr {h f g} (hf : Valid p s h f) (hg : Valid p s h g)
    (he : f =ᵐ[rays] g) : C.val T h f = C.val T h g :=
  le_antisymm (C.val_mono T hf hg he.le) (C.val_mono T hg hf he.symm.le)

end WChip

end OAI.NumberTheory.Langlands.WeightMonodromy
