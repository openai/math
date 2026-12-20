module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Bars

/-!
# Intermediate lattices

Stable cuts on a window are exactly intermediate lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR
namespace Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

theorem Reads.adm_zero {X : H.Obj} {R} (h : T.Reads X R) :
    T.Adm (fun x ↦ R x 0) := fun a b ↦
  (Adm.top.project ((h.arg 0).and (Reads.see a b)) a).congr fun _ ↦
    ⟨fun ⟨x, _, hx, _, e⟩ ↦ ⟨x, hx, e⟩,
     fun ⟨x, hx, e⟩ ↦ ⟨x, trivial, hx, x.property, e⟩⟩

namespace Lat
variable {L K P Q : T.Lat}

def Stable (U : (L.window K).Cut) : Prop :=
  ∀ ⦃s⦄ (hs : 0 ≤ s), ∀ ⦃x⦄, x ∈ U → shiftWin s (L.down_le hs) (K.down_le hs) x ∈ U

theorem stable_cut (P L K : T.Lat) : Stable (P.cut L K) := by
  intro s hs z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  rw [shiftWin_cls]
  exact mem_cut.mpr ⟨_, P.rolls hs hx, rfl⟩

theorem cut_mono (h : P ≤ Q) (L K) : P.cut L K ≤ Q.cut L K := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨_, h hx, rfl⟩

theorem cls_mem_cut_of_inf (h : L ⊓ K ≤ P) (x) :
    L.cls K x ∈ P.cut L K ↔ x.val ∈ P := by
  rw [mem_cut]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have h' : x.val - y.val ∈ P :=
    h ⟨L.sub_mem x.property y.property, (L.cls_eq_cls ..).mp e.symm⟩
  simpa using P.add_mem h' hy

theorem cls_mem_cut (h : K ≤ P) (x) :
    L.cls K x ∈ P.cut L K ↔ x.val ∈ P :=
  cls_mem_cut_of_inf (inf_le_right.trans h) _

theorem cut_le_cut_iff (h : P ≤ L) (k : K ≤ Q) :
    P.cut L K ≤ Q.cut L K ↔ P ≤ Q :=
  ⟨fun g _ hx ↦ (cls_mem_cut k ⟨_, h hx⟩).mp (g (mem_cut.mpr ⟨_, hx, rfl⟩)),
    fun g ↦ cut_mono g _ _⟩

theorem ker_trim (h : L ≤ P) (k : K ≤ Q) : (trim h k).ker = Q.cut L K := by
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [cls_mem_cut k, Obj.Hom.mem_ker, trim_cls, cls_eq_zero]

theorem range_trim (h : P ≤ L) (K) : (trim h (le_refl K)).range = P.cut L K := by
  ext z
  rw [Obj.Hom.mem_range, mem_cut]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := P.cls_surj K y
    rw [trim_cls]
    exact ⟨_, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, trim_cls h le_rfl ⟨_, hx⟩⟩

@[simp] theorem inf_cut (L P K : T.Lat) : (L ⊓ P).cut L K = P.cut L K := by
  refine le_antisymm (cut_mono inf_le_right _ _) ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨_, ⟨x.property, hx⟩, rfl⟩

theorem len_cut (P L K : T.Lat) : len (P.cut L K) = M.unit * gap (L ⊓ P) K := by
  rw [← inf_cut, ← range_trim inf_le_left, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (trim_inj _ _ inf_le_right), Obj.len_top, vol_window]

theorem len_cut_of_le (h : K ≤ P) (k : P ≤ L) :
    len (P.cut L K) = M.unit * (len P - len K) := by
  rw [len_cut, inf_eq_right.mpr k, gap, inf_eq_right.mpr h]

variable {U V : (L.window K).Cut}

theorem adm_cls_mem (U : (L.window K).Cut) :
    T.Adm (fun x ↦ ∃ h, L.cls K ⟨x, h⟩ ∈ U) :=
  ((L.reads_cls K).post U.proj).adm_zero.congr fun _ ↦
    ⟨by rintro ⟨_, ⟨_, rfl⟩, e⟩; exact ⟨_, (U.proj_eq_zero _).mp e⟩,
     fun ⟨h, hx⟩ ↦ ⟨_, ⟨h, rfl⟩, (U.proj_eq_zero _).mpr hx⟩⟩

namespace Stable

/-- Preimage lattice. -/
def pull (h : Stable U) : T.Lat where
  sg := {
    carrier := {x | ∃ hx, L.cls K ⟨x, hx⟩ ∈ U}
    zero_mem' := ⟨L.zero_mem, by change L.cls K 0 ∈ U; simp⟩
    add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨L.add_mem hx hy, ?_⟩
      change L.cls K (⟨x, hx⟩ + ⟨y, hy⟩) ∈ U
      rw [map_add]
      exact U.sg.add_mem hx' hy'
    neg_mem' := by
      rintro x ⟨hx, hx'⟩
      refine ⟨L.neg_mem hx, ?_⟩
      change L.cls K (-⟨x, hx⟩) ∈ U
      rw [map_neg]
      exact U.sg.neg_mem hx'
  }
  adm := adm_cls_mem U
  rolls := by
    rintro s hs x ⟨hx, hx'⟩
    have g := h hs hx'
    rw [shiftWin_cls] at g
    exact ⟨L.rolls hs hx, g⟩
  upper := by
    obtain ⟨a, ha⟩ := L.upper
    exact ⟨a, fun _ ⟨hx, _⟩ ↦ ha hx⟩
  lower := by
    obtain ⟨a, ha⟩ := (L ⊓ K).lower
    refine ⟨a, fun x hx ↦ ⟨(ha hx).1, ?_⟩⟩
    rw [(L.cls_eq_zero _ _).mpr (ha hx).2]
    exact U.sg.zero_mem

variable (h : Stable U)

theorem mem_pull {x} : x ∈ h.pull ↔ ∃ hx, L.cls K ⟨x, hx⟩ ∈ U := .rfl

@[simp] theorem val_mem_pull (x : L.sg) : x.val ∈ h.pull ↔ L.cls K x ∈ U :=
  ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩

theorem pull_le : h.pull ≤ L := fun _ ⟨hx, _⟩ ↦ hx

theorem inf_le_pull : L ⊓ K ≤ h.pull := by
  rintro x ⟨hx, hx'⟩
  refine h.mem_pull.mpr ⟨hx, ?_⟩
  rw [(L.cls_eq_zero _ _).mpr hx']
  exact U.sg.zero_mem

theorem le_pull (k : K ≤ L) : K ≤ h.pull :=
  (le_inf k le_rfl).trans h.inf_le_pull

@[simp] theorem cut_pull : h.pull.cut L K = U := by
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [cls_mem_cut_of_inf h.inf_le_pull, val_mem_pull]

theorem len_pull (k : K ≤ L) : len h.pull = len K + len U / M.unit := by
  rw [← congrArg len h.cut_pull, len_cut_of_le (h.le_pull k) h.pull_le,
    mul_div_cancel_left₀ _ M.pos.ne', add_sub_cancel]

end Stable

theorem pull_cut (h : K ≤ P) (k : P ≤ L) : (P.stable_cut L K).pull = P := by
  ext x
  simp only [Stable.mem_pull, cls_mem_cut h]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨k hx, hx⟩⟩

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
