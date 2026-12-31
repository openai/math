module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
public import OAI.NumberTheory.Langlands.Active.Vault
public import OAI.NumberTheory.Langlands.Zoom
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # All supported arrows are actors in the rank case -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

abbrev Stored.vault {A C : Ac} [Tensor A] {F : AF A C}
    {d : Active F} {S : Store} (D : Stored S d) : d.Vault S where
  bank r := {
    ok := D.Supports r
    map := D.supports_passive r
    seq i j := Supports.seq i j
    wl x _ _ _ h := h.wl x
  }
  mono h _ _ _ k := Supports.mono k h
  commute i j := Supports.commute i j
  tiny _ k := (Supports.shrink k).imp fun _ h => ⟨h.2.1,h.1,h.2.2⟩

variable {A : Ac.{0}} [Tensor A]

lemma Stock.len_eq_rank [Abel A] [Measured A] {S : Store} (W : Stock A S) [W.Sound]
    (s : W.F.Scales 1) (x : A) : len A x = W.rank x :=
  (s.len_eq x).symm.trans (W.len_eq x)

lemma Stock.deep [Abel A] [Measured A] {S : Store} (W : Stock A S) [W.Sound]
    (s : W.F.Scales 1) : W.stored.vault.Deep (len A) where
  unit := (W.len_eq_rank s _).trans W.port.rank_unit
  bip := (len A).bip
  width r h := (Stock.Sound.avail (W := W) r h).imp fun _ e => (W.len_eq_rank s _).trans e
  iso b e := by
    obtain ⟨i⟩ := Stock.Sound.rich (W := W) ((s.len_eq _).trans (e.trans (s.len_eq _).symm))
    obtain ⟨j,k⟩ := W.stored.exists_iso b i
    exact ⟨j,k,k.inv⟩

namespace LatticeModifications.Bench.Bind.Fits
variable {B : Bench} {W : Stock A B.S} {l : B.Bind W} (h : l.Fits)
  {x y : B.N} {r : B.S.Region}
include h

lemma holds {f : B.Arr x y} (k : B.s.Supports r f) : W.stored.Supports r (l.arr f) := by
  intro m n a
  rw [← h.move,← h.move,k a]

lemma lift (b : B.S.Bank r) {g : W.arr (l.t x) (l.t y)} (k : W.stored.Supports r g) :
    ∃ f : B.Arr x y, B.s.Supports r f ∧ l.arr f = g := by
  obtain ⟨_,s,w,i⟩ := k.shrink
  obtain ⟨m,a,d,-⟩ := b.fresh s
  obtain ⟨f,e⟩ := h.full g
  exact ⟨_,(B.s.supports_move m f).mono (d.trans (sup_le w le_rfl)),
    by rw [h.move,e,i.fix a]⟩

end LatticeModifications.Bench.Bind.Fits

lemma Stock.zoom_dim [Abel A] [Measured A] {S : Store} (W : Stock A S) [W.Sound]
    [ZoomKit] (s : W.F.Scales 1) : Nonempty (W.A.Zoom (len A)) := by
  refine ZoomKit.exists_zoom _ _ ?_ (len _).nonneg fun f x => ?_
  · intro x
    obtain ⟨_,⟨i⟩⟩ := W.essSurj x
    exact ⟨_,_,i.hom_epic⟩
  · rw [W.len_eq_rank s]
    exact W.port.rk_wr ..

lemma Active.Zoom.as_active {C : Ac} [Abel C] [Measured C]
    {F : AF A C} {d : Active F} {r} (z : d.Zoom r) : z.zip.active = d := by
  suffices ∀ v w : Active F, @Active.wr _ _ _ _ v = @Active.wr _ _ _ _ w → v = w by
    apply this
    funext _ _ f y
    exact (z.zip.move _ _).hom_isIso.cancel_left.mp ((z.zip.zip_right f y).trans (z.wr f y))
  rintro ⟨⟩ ⟨⟩ e
  congr

end OAI.NumberTheory.Langlands
