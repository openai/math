module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Interval

/-!
# Totalized interval maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness


set_option synthInstance.maxSize 4096

namespace Stage.Obj.Hom
variable {C : Stage} {X Y Z : C.Obj} (D N : X.Cut) (E M : Y.Cut) (K L : Z.Cut)
open Classical in
def patch (f : X ⟶ₒ Y) : D.interval N ⟶ₒ E.interval M :=
  if h : f.map D ≤ E ∧ f.map N ≤ M then f.intervalMap D N E M h.1 h.2 else 0

variable {D N E M K L} {f g : X ⟶ₒ Y}

theorem patch_eq (hd : f.map D ≤ E) (hn : f.map N ≤ M) :
    f.patch D N E M = f.intervalMap D N E M hd hn :=
  dite_eq_left ⟨hd,hn⟩

@[simp] theorem patch_id : X.id.patch D N D N = (D.interval N).id := by
  rw [patch_eq,intervalMap_id] <;> simp

@[simp] theorem patch_one : (1 : X ⟶ₒ X).patch D N D N = 1 := patch_id

theorem patch_add (hd : f.map D ≤ E) (hn : f.map N ≤ M)
    (kd : g.map D ≤ E) (kn : g.map N ≤ M) :
    (f + g).patch D N E M = f.patch D N E M + g.patch D N E M := by
  rw [patch_eq hd hn,patch_eq kd kn,← intervalMap_add,patch_eq]

theorem comp_patch {t : Y ⟶ₒ Z} (hd : t.map E ≤ K) (hn : t.map M ≤ L)
    (kd : f.map D ≤ E) (kn : f.map N ≤ M) :
    (t.patch E M K L).comp (f.patch D N E M) = (t.comp f).patch D N K L := by
  rw [patch_eq hd hn,patch_eq kd kn,intervalMap_comp,patch_eq]

theorem patch_mul {f g : X ⟶ₒ X} (hd : f.Stable D) (hn : f.Stable N)
    (kd : g.Stable D) (kn : g.Stable N) :
    (f * g).patch D N D N = f.patch D N D N * g.patch D N D N :=
  (comp_patch hd hn kd kn).symm

end Stage.Obj.Hom

namespace Tower.Hom
variable {H : Stage} {M : H.Motion} {T S : Tower M}
  (D N : T.Sub) (h : D ≤ N) (E P : S.Sub) (k : E ≤ P)

open Classical in
def patch (f : T ⟶ₜ S) : D.interval N h ⟶ₜ E.interval P k :=
  if l : f.Carries D E ∧ f.Carries N P then f.intervalMap D N h E P k l.1 l.2 else 0

variable {D N E P} {f : T ⟶ₜ S}

theorem patch_eq (hd : f.Carries D E) (hn : f.Carries N P) :
    f.patch D N h E P k = f.intervalMap D N h E P k hd hn :=
  dite_eq_left ⟨hd,hn⟩

theorem Sends.patch (hd : f.Carries D E) (hn : f.Carries N P) {L K} (hs : f.Sends L K) :
    (f.patch D N h E P k).Sends (D.intervalLat N h L) (E.intervalLat P k K) := by
  rw [patch_eq h k hd hn]
  exact hs.intervalMap ..

end Tower.Hom
end OAI.NumberTheory.ShaFiniteness
