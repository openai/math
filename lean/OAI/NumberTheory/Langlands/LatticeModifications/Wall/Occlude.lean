module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ray
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


variable [PerfectRing A R.p] [PerfectRing B R.p]
open _root_.OAI.NumberTheory.Langlands.Witt

lemma Badge.occluded (b : Badge S A) {φ : A ⟶ B} (inj : Function.Injective φ) {a}
    (h : S.PoleBound (b.map φ).pole a) : S.PoleBound b.pole a := by
  rw [poleBound_iff] at h ⊢
  intro i
  have hh := h i
  rw [map_g,Gauge.Bounded,← map_inv] at hh
  exact ⟨fun e i k => (Laurent.fil_map_iff (f := φ.hom.toRingHom) inj).mp (hh.1 e i k),
    fun e i k => (Laurent.fil_map_iff (f := φ.hom.toRingHom) inj).mp (hh.2 e i k)⟩

variable {K : CFF.FunctionField R.k} {T : Finset K.Places}
  (b : BG Y K T) (r : Reading D O) (s : Y.gd.Pixel) {j : R.JAll} {a : ℕ}

lemma BG.occlusion (pb : S.PoleBound (j • b.gen).badge.pole a)
    (sel : point b.gen.pt ⊥ ∈ s.set) (d : D.Stone)
    (event : MulOpposite.op j • d ∈ b.event r) :
    (r.piece s a d).Mem (j • b.main) ∧ ∀ w, (r.piece s a d).Mem (j • b.sat w) := by
  have sub := b.song.audible_subset s.closed s.stable sel
  constructor
  · refine ⟨Badge.occluded _ (φ := K.regGen T) (fun _ _ => Subtype.ext) ?_,
      (RootPt.mem_event_smul ..).mpr event.1, ?_⟩
    · change S.PoleBound ((j • b.main).map _).badge.pole _
      rw [RootPt.marker_map]
      exact pb
    intro q
    exact sub ⟨_,inferInstance,b.main.pt,K.regGen T,fun _ _ => Subtype.ext,
      _,Y.gd.edge_id b.song.gen,q,rfl⟩
  · intro w
    refine ⟨Badge.occluded _ (φ := K.locGen w) (fun _ _ => Subtype.ext) ?_,
      (RootPt.mem_event_smul ..).mpr (b.event_sat r w event),?_⟩
    · change S.PoleBound ((j • b.sat w).map _).badge.pole _
      rw [RootPt.marker_map,← b.compat w,← RootPt.act_smul]
      change S.PoleBound (Badge.act _ _ _).pole _
      rw [Badge.pole_act]
      exact pb
    intro q
    exact sub ⟨_,inferInstance,(b.sat w).pt,K.locGen w,fun _ _ => Subtype.ext,
      _,b.song.edge w,q,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
