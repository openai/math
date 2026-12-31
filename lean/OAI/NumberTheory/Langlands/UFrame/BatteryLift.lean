module

public import OAI.NumberTheory.Langlands.LawBattery
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Battery lifting

Under the battery hypotheses in the attainment theorem:
* lift countably many arrows, on given representatives, after passing to
  a battery (with component masses precisely 1);
* for isomorphisms between mass-matched representatives, realize by
  families of isomorphisms, allowing two rounds of battery amplification.

Both arguments use that generalized inverses are available after large
enough amplification. For a family inducing an isomorphism the generalized
inverse, regardless of choices, induces the inverse in the ultraproduct.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter

namespace UFrame

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{0}]

local notation "P" => U.ranked C
local notation "B" => ULPlan.cat P

/-- Component masses precisely one. -/
def CellBattery (W : B) : Prop := ∀ i, len (C i) (W.rep i) = 1

theorem CellBattery.mass {W : B} (h : CellBattery W) : len B W = 1 :=
  tendsto_nhds_unique (U.ranked_transfers C W) (tendsto_const_nhds.congr' <|
    Eventually.of_forall (fun i => (h i).symm))

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

theorem exists_cell_battery [∀ i, AllLengths (C i)] {W : B} (h : len B W = 1) :
    ∃ D, CellBattery D ∧ FitsIn W D := by
  let w (i) := len (C i) (W.rep i)
  have t : Tendsto w U.f (𝓝 1) := h ▸ U.ranked_transfers C W
  choose x hx using fun i => AllLengths.exists_len (C := C i) (w i)⁻¹
    (inv_nonneg.mpr ((len (C i)).nonneg _))
  have s : Tendsto (fun i => len (C i) (x i)) U.f (𝓝 1) := by simpa [hx] using t.inv₀ one_ne_zero
  let X : B := (P).obj x ⟨_,s.eventually (ge_mem_nhds (lt_add_one _))⟩
  let d i := if 0 < w i then W.rep i ⊗ₒ x i else tUnit (C i)
  have hd (i) : len (C i) (d i) = 1 := by
    unfold d
    split
    · next g => rw [len_tObj,hx]; exact mul_inv_cancel₀ g.ne'
    · exact len_tUnit _
  let D : B := (P).obj d ⟨_,Eventually.of_forall (fun i => (hd i).le)⟩
  have e : ∀ᶠ i in U.f, ∃ f : Mor ((W ⊗ₒ X).rep i) (d i), f.IsIso := by
    filter_upwards [t.eventually (lt_mem_nhds zero_lt_one)] with i hi
    rw [show d i = W.rep i ⊗ₒ x i from ite_eq_left hi]
    exact ⟨_,.aid _⟩
  obtain ⟨_,hf⟩ := U.eventually_exists.mp e
  exact ⟨D,hd,X,⟨((P).map_isIso (W ⊗ₒ X) D hf).iso⟩⟩

theorem ranked_map_wr (X Y W : B) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P).map (X ⊗ₒ W) (Y ⊗ₒ W) (fun i => f i ▷ₐ W.rep i) = (P).map X Y f ▷ₐ W := by
  rw [(P).map_tensor, (P).map_aid]

variable {J : Type*} [Countable J] (rich : ∀ i, BatteryRich (C i))
include rich

/-- Lift inverses using generalized inverses. -/
private theorem battery_map_inv (X Y : J → B) (f : ∀ j i, Mor ((X j).rep i) ((Y j).rep i))
    (hf : ∀ j, ((P).map _ _ (f j)).IsIso) :
    ∃ W : B, CellBattery W ∧ ∀ j, ∃ g,
      (P).map (Y j ⊗ₒ W) (X j ⊗ₒ W) g ≫ₐ ((P).map (X j) (Y j) (f j) ▷ₐ W) = aid _ ∧
      ∀ i, len (C i) ((X j).rep i) = len (C i) ((Y j).rep i) → (g i).IsIso := by
  have request (i) := by
    have := (rich i).sequences.countable
    have := batteryFilter.len_neBot (C i)
    exact ((batteryFilter.mass (len (C i))).and
      (eventually_countable_forall.mpr (fun j => (rich i).eventually_inv (f j i)))).exists
  choose w hw q using request
  let W : B := (P).obj w ⟨_,Eventually.of_forall (fun i => (hw i).le)⟩
  refine ⟨W,hw,fun j => ?_⟩
  choose g hg b using fun i => q i j
  refine ⟨g,?_,b⟩
  apply ((tRight W).map_isIso (hf j)).cancel_left.mp
  change (P).map _ _ (f j) ▷ₐ W ≫ₐ _ = (P).map _ _ (f j) ▷ₐ W ≫ₐ _
  rw [Mor.seq_aid, ← ranked_map_wr, ← (P).map_seq, ← (P).map_seq]
  exact (P).map_congr _ _ hg

theorem battery_map {X Y : J → B} (f : ∀ j, Mor (X j) (Y j)) :
    ∃ W : B, CellBattery W ∧ ∀ j, ∃ g,
      (P).map (X j ⊗ₒ W) (Y j ⊗ₒ W) g = (f j) ▷ₐ W := by
  choose Z s k hs hk using fun j => (P).roof (f j)
  obtain ⟨W,b,h⟩ := battery_map_inv rich Z X s hs
  refine ⟨W,b,fun j => ?_⟩
  obtain ⟨g,hg,-⟩ := h j
  refine ⟨fun i => g i ≫ₐ k j i ▷ₐ W.rep i, ?_⟩
  rw [(P).map_seq _ (Z j ⊗ₒ W), ranked_map_wr, ← hk, wr_seq, ← Mor.seq_assoc,hg,Mor.aid_seq]

theorem battery_iso {X Y : J → B} (e : ∀ j, IsoA (X j) (Y j))
    (h : ∀ j i, len (C i) ((X j).rep i) = len (C i) ((Y j).rep i)) :
    ∃ V W : B, CellBattery V ∧ CellBattery W ∧
      ∀ j, ∃ d : ∀ i,
        IsoA (((X j ⊗ₒ V) ⊗ₒ W).rep i) (((Y j ⊗ₒ V) ⊗ₒ W).rep i),
        (P).map ((X j ⊗ₒ V) ⊗ₒ W) ((Y j ⊗ₒ V) ⊗ₒ W) (fun i => (d i).hom)
          = ((e j).hom ▷ₐ V) ▷ₐ W := by
  obtain ⟨V,b,r⟩ := battery_map rich fun j => (e j).inv
  choose f hf using r
  obtain ⟨W,c,s⟩ := battery_map_inv rich _ _ f
    fun j => by rw [hf]; exact (tRight V).map_isIso (e j).inv_isIso
  refine ⟨V,W,b,c,fun j => ?_⟩
  obtain ⟨g,hg,k⟩ := s j
  have a (i) : (g i).IsIso := by
    apply k
    change len (C i) ((Y j).rep i ⊗ₒ V.rep i) = len (C i) ((X j).rep i ⊗ₒ V.rep i)
    rw [len_tObj,len_tObj,h]
  rw [hf] at hg
  let d := (tRight W).iso ((tRight V).iso (e j))
  exact ⟨fun i => (a i).iso,d.inv_isIso.cancel_right.mp (hg.trans d.hom_inv.symm)⟩

end UFrame
end OAI.NumberTheory.Langlands

