module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Badge.Mast
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Views
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Coarse

/-!
# Thermal cost identities and census

On the high side use the duo tag (near static), add the cab tag,
then subtract full heat. Low decomposes immediately.
All levels bounded independently of depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Badge

variable {X : Input p} (r : Badge X)


lemma packed (v : X.V r.m) :
    Packed (r.duo v) (X.cab v) r.upper where
  reads e := (Prod.mk.inj e).1
  full {z z'} e g := (X.tip v).injective <| Prod.ext g (Prod.mk.inj e).2
  size := by
    change Nat.card (bit p r.f × _) * _ = _ * Nat.card (bit p r.m × _)
    rw [Nat.card_prod,Nat.card_prod]
    ring

variable {S : Static} {C : Climate S} (h : C.Valid)
include h

lemma clear (v : X.V r.m) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (r.duo v) t + C.tag (X.cab v) t + C.thermal r.word (-t) =
      C.tag (r.y v) t := by
  rw [(r.packed v).merge h ht]
  exact Placed.cancel h (placed_tag h _ _) _

lemma split_x (u : X.V r.m) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (r.x u) t = C.tag (r.upper.trans (.left _ _)) t + C.tag (X.van u) t := by
  let move := relabel (A := r.word) (B := r.word) (X.slide u)
  have e : C.tag (r.upper.trans (.left _ (X.tail _))) t =
      C.tag ((r.upper.trans (.left _ _)).trans move) t :=
    h.tag_eq_hot ht (fun _ _ => Iff.rfl)
  rw [e,Climate.tag_trans C _ move, x, Input.van, Climate.tag_trans, Climate.tag_trans C _ move,
    ← Rack.run_add]
  apply congrArg
  rw [rest, tag_prod h, Climate.tag_refl, weave, Climate.tag_trans]
  rfl

lemma extra : r.drum.extra C = 0 := by
  let a := (Port.right r.drum.core blank).trans r.drum.mount
  change C.tag a _ = _
  rw [← h.tag_zero a, ← dist_eq_zero,h.dist_tag,card_blank,Nat.cast_one,log_one,sqrt_zero,mul_zero]

omit h

lemma mast_flag {c : Cartridge X r.m} (v : c.C.Valid) (s : Side) (e : Band) (j : X.Axis) :
    (r.mast c s).flag c.C e j = (((r.mast c s).stroke e j).flag c.C).scale (Nat.card X.Axis) := by
  have ht : (r.mast c s).tag c.C e j = ((r.mast c s).stroke e j).tag c.C := by
    funext i
    rw [Texture.tag,extra _ v,ite_self,add_zero]
  rw [Texture.flag,ht]
  rfl

lemma full : r.drum.level r.word = 4*X.q := by
  rw [Drum.level,amp_sq,word,X.card_dial]
  simp only [Nat.cast_pow, log_pow]
  rw [inv_mul_eq_iff_eq_mul₀ r.weight_pos.ne']
  simp only [weight,m,f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma total : r.drum.f = 4*X.q := by
  rw [← r.full,Drum.f,Drum.level,Drum.level,
    show Nat.card r.drum.body = Nat.card r.word from Nat.card_congr r.door]

lemma high : r.drum.level (r.target .high) = 3 := by
  have := r.refund 0
  rw [zero_div,sub_zero,sub_zero] at this
  exact this

end Badge
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
