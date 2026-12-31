module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift

/-!
# Currents under shifts and reflections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

open Portico

variable {c : Current S S'} {P Q : Portico M N src}
  {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}

lemma projects.map {A x u} (h : projects X (A := A) x u)
    (f : X.Map M) : projects M (f.map.app x) u := by
  unfold projects at *
  rw [← comp_app f.map,f.over,comp_app,f.layer.base,h,S.forget_forget]

lemma projects.shift {A} (s : Shift X v M src) {x : V A} {u} (h : projects X (v.app x) u) :
    projects M (src.app (s.via.app x)) u := by
  rw [← comp_app,s.comm]
  exact h.map _

lemma faces.lift {A} (u : M.port src A) (i) :
    faces M ((M.gate src).app u) i ↔ projects M (src.app u.val.2) i.x := by
  rw [faces_iff,← u.2]; rfl

lemma Runs.pre (h : Runs c P) (s : Shift X v M src) : Runs c (P.pre s) where
  special := by
    intro _ _ _ _ _ u i e
    rw [P.pre_sp]
    exact h.special (s.sp.app u) i ((faces.lift ..).mpr
      (projects.shift s ((faces.lift ..).mp e)))
  ray u r t e := h.ray (s.via.app u) r (by
    rw [← comp_app s.via,s.comm,comp_app,shift_base s.map s.unit,t]) (e.shift s)

lemma Reads.pre (s : Shift X v M src)
    {p : Scan D O.reed} {p' : Scan D L.reed} {q : Scan D O'.reed}
    (e : Reads c P p q) (r : s.map.layer.reed.Reads p' p) :
    Reads c (P.pre s) p' q where
  runs := e.runs.pre s
  picks := by
    intro _ _ _ _ _ u i j d t g
    rw [pre_sp,pre_top]
    apply e.picks (s.sp.app u) i j d t
    rw [← comp_app s.sp, s.gate_comm, comp_app]
    rw [← comp_app,s.map.special.over]
    exact (congrArg s.map.layer.reed.f.app g).trans (r i d)

lemma Runs.also (e : Runs c P)
    {L' : Layer S'} {Y : Model L' T'} {Q : Portico M Y src}
    (h : ∀ {A} (x : U A) (y), projects N (P.tgt.app x) y → projects Y (Q.tgt.app x) y) :
    Runs c Q where
  special := by
    intro _ _ _ _ _ u i g
    obtain ⟨j,t,k⟩ := e.special u i g
    exact ⟨j,t,faces_iff.mpr (h u.val.2 _ (faces_iff.mp k))⟩
  ray u r t g := by
    obtain ⟨s,l,k⟩ := e.ray u r t g
    exact ⟨s,l,h u _ k⟩

lemma projects_plain {A} (x : N.space A) (y) :
    projects N x y ↔
      projects (show Model (.plain S' O'.level) T' from Stage.trivial _)
        (O'.forget.app (N.map.app x)) y :=
  Iff.rfl

lemma Runs.forget {P : Arch M (.plain S' O'.level) T' src}
    (e : Runs c P)
    (h : Q.tgt ≫ N.map ≫ O'.forget = P.tgt) : Runs c Q :=
  e.also (fun x y g => (projects_plain ..).mpr (by
    rw [← h] at g
    exact g))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
