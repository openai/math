module

public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
public import OAI.NumberTheory.Langlands.SpoolLength

/-!
# Spool supply

Peeling towers can be assembled componentwise: for bounded output wires,
bounded root carriers imply bounded carriers above them, and conversely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac

namespace Spigot

variable {N : Ac} [Tensor N] {Y : N} {b t : Spigot Y}
variable {p : Mor t.carrier b.carrier} {n : ℕ}

private theorem leaf_inv (h : Tower b 0 t p) : t = b := by cases h; rfl

private theorem leaf_inv' {p : Mor b.carrier b.carrier} (h : Tower b 0 b p) :
    p = aid _ := by cases h; rfl

private theorem child (h : Tower b (n+1) t p) :
    ∃ c π, ∃ q : Mor t.carrier (carrier c ⊗ₒ Y),
      Tower b n c π ∧
      (bip.lift p q).IsIso ∧
      t.val ≫ₐ Y ◁ₐ p =
        p ≫ₐ b.val + q ≫ₐ π ▷ₐ Y ≫ₐ (tBraid _ _).hom ∧
      t.val ≫ₐ Y ◁ₐ q =
        q ≫ₐ c.val ▷ₐ Y ≫ₐ (tAssoc _ _ _).hom := by
  cases h with | fork a b c d => exact ⟨_, _, _, a, b, c, d⟩

private theorem root_le {r : N → ℝ} (hr : IsRank r) (h : Tower b n t p) :
    r b.carrier ≤ r t.carrier := by
  cases h with
  | leaf => exact le_rfl
  | fork _ f =>
    rw [hr.iso f.iso, hr.bip]
    exact le_add_of_nonneg_right (hr.nonneg _)

end Spigot


namespace UFrame

open Spigot

variable {I : Type*} (U : UFrame I) {N : I → Ac} [∀ i, Tensor (N i)]
  (S : ∀ i, SpoolData (N i)) (hr : ∀ i, IsRank (S i).mass) (Y : U.spool S)

def spoolSpigot (t : ∀ i, Spigot (Y.1 i))
    (h : (U.spoolSub' S).mem fun i => (t i).carrier) : Spigot Y where
  carrier := ⟨_, h⟩
  val := U.spoolMor S _ _ (fun i => (t i).val)

private theorem iso_pi {X Y : U.spool S} (f : Mor X Y)
    (h : ∀ i, ((U.spoolEval S i).map f).IsIso) : f.IsIso :=
  ⟨U.spoolMor S _ _ (fun i => (h i).iso.inv),
    U.spool_ext S (fun i => (h i).iso.hom_inv),
    U.spool_ext S (fun i => (h i).iso.inv_hom)⟩

include hr

private theorem pack_tower (b : ∀ i, Spigot (Y.1 i)) (hb) (n)
    (t : ∀ i, Spigot (Y.1 i)) (p : ∀ i, Mor (t i).carrier (b i).carrier)
    (h : ∀ i, Tower (b i) n (t i) (p i)) :
    ∃ ht, Tower (U.spoolSpigot S Y b hb) n (U.spoolSpigot S Y t ht)
      (U.spoolMor S _ _ p) := by
  induction n generalizing t with
  | zero =>
    obtain rfl : t = b := funext fun i => leaf_inv (h i)
    obtain rfl : p = _ := funext fun i => leaf_inv' (h i)
    exact ⟨hb,.leaf⟩
  | succ n ih =>
    choose c π q hc sp l r using fun i => child (h i)
    obtain ⟨bc,tow⟩ := ih c π hc

    let sum := bip (U.spoolSpigot S Y b hb).carrier ((U.spoolSpigot S Y c bc).carrier ⊗ₒ Y)
    have bt : (U.spoolSub' S).mem fun i => (t i).carrier := by
      obtain ⟨k,hk⟩ := sum.property
      exact ⟨k,hk.mono fun i hi => ((hr i).iso (sp i).iso).le.trans hi⟩
    refine ⟨bt, .fork (child := U.spoolSpigot S Y c bc)
      (q := U.spoolMor S _ _ q) tow (iso_pi U S _ ?_) ?_ ?_⟩
    · exact sp
    · exact U.spool_ext S l
    · exact U.spool_ext S r


theorem spool_hot (t : ∀ i, Spigot (Y.1 i)) (bt) (h : ∀ i, (t i).Hot) :
    (U.spoolSpigot S Y t bt).Hot := by
  choose seq init tower using h
  choose p hp using tower
  obtain rfl : t = fun i => seq i 0 := (funext init).symm
  have bd (n : ℕ) : (U.spoolSub' S).mem fun i => (seq i n).carrier := by
    induction n with
    | zero => exact bt
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k,hk.mono fun i hi => (root_le (hr i) (hp i n)).trans hi⟩
  refine ⟨fun n => U.spoolSpigot S Y _ (bd n), rfl, fun n => ?_⟩
  obtain ⟨_,tow⟩ := pack_tower U S hr Y _ (bd (n+1)) _ _ _ (fun i => hp i n)
  exact ⟨_, tow⟩

theorem spool_rotor (t : ∀ i, Spigot (Y.1 i)) (h : ∀ i, (t i).Rotor (S i).mass) :
    ∃ bt, (U.spoolSpigot S Y t bt).Rotor (U.spoolMass S).mass := by
  have bt : (U.spoolSub' S).mem fun i => (t i).carrier :=
    ⟨1, Eventually.of_forall fun i => (h i).rank.le⟩
  exact ⟨bt,U.spool_hot S hr Y t bt (fun i => (h i).hot),
    tendsto_nhds_unique (U.tendsto_spoolMass S _) (tendsto_const_nhds.congr fun i =>
      (h i).rank.symm)⟩


/-- A spool multiplier whose components are rotors is itself a rotor. -/
theorem rotor_of_cells (t : Spigot Y)
    (h : ∀ i, Rotor (Y := Y.val i) ⟨t.carrier.val i, (U.spoolEval S i).map t.val⟩ (S i).mass) :
    t.Rotor (U.spoolMass S).mass := by
  obtain ⟨_,rt⟩ := U.spool_rotor S hr Y _ h
  exact rt

theorem spool_supply (h : ∀ i, Supply (S i).mass) : Supply (U.spoolMass S).mass := by
  intro X
  choose t ht using fun i => h i (X.val i)
  obtain ⟨_,r⟩ := U.spool_rotor S hr X t ht
  exact ⟨_,r⟩

omit hr

theorem op_spool_supply (hr : ∀ i, IsRank (S i).op.mass) (h : ∀ i, Supply (S i).op.mass) :
    Supply (U.spoolMass S).op.mass :=
  U.spool_supply (fun i => (S i).op) hr h

end UFrame

namespace Spigot

theorem Supply.ofSurj {M N : Ac} [Tensor M] [Tensor N] {r : M → ℝ} {r' : N → ℝ}
    (F : TFun M N) (hr : ∀ X, r' (F X) = r X) (hs : Function.Surjective F.toAF.obj)
    (h : Supply r) : Supply r' := by
  intro Y
  obtain ⟨X,rfl⟩ := hs Y
  obtain ⟨v,hv⟩ := h X
  exact ⟨_, hv.map F.toSTFun hr⟩

end Spigot

end OAI.NumberTheory.Langlands
