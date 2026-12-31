module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.Knit
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.Wheel
public import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Disjoint chart actions -/

public section
namespace OAI.NumberTheory.Langlands.WireSys.Amplifier
open scoped Ac
universe u

variable {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {S : Store} {B : ChartBook S} {K : PackOn B N}
    (A : p.sys.Amplifier K q.sys)
    {X X' Y Y' : N}

variable {i j k : B.Chart} (h : B.Split i j k)
    (x : p.sys.pred ((K.bat i ⊗ₒ X) ⊗ₒ K.bat j ⊗ₒ Y))

open bip in
theorem knit_wr (f : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ X'))) :
    A.knit h ((p.active.wr f _).push x) =
      (q.active.wr (A.spin i f) _).push (A.knit h x) := by
  let Z := K.bat j ⊗ₒ Y
  let g := ((tLeft (K.bat i)).seq F).graphSb f
  let r := p.sys.ten.cyl Z g
  have eq : A.close i g = G.graphSb (A.spin i f) :=
    Porthole.Emb.graph (A.socket i) f
  have pth := (((tLeft (K.bat i)).seq ((tRight Z).seq F))).push_via_graph
    (X := X) (Y := X') (p.active.wr f Z) x
  have pg : r = ((tLeft (K.bat i)).seq ((tRight Z).seq F)).graphSb (p.active.wr f Z) :=
    (p.ten.cylWireHom Z).wireSb_graph_seq (tLeft (K.bat i)) f
  have qth := ((tRight Y).seq G).push_via_graph
    (X := X) (Y := X') (q.active.wr (A.spin i f) Y) (A.knit h x)
  have qg : A.knit h r = ((tRight Y).seq G).graphSb (q.active.wr (A.spin i f) Y) := by
    rw [A.knit_cyl h g, eq]
    exact q.ten.cyl_graph ..
  rw [pth, qth, ← pg, ← qg]
  change A.knit h (p.sys.map ((K.bat i ◁ₐ snd) ▷ₐ Z)
    (r ⊓ p.sys.pre ((K.bat i ◁ₐ fst) ▷ₐ Z) x)) = _
  rw [knit_map, knit_inf, knit_pre]
  rfl

theorem knit_wl (f : Mor (F (K.bat j ⊗ₒ Y)) (F (K.bat j ⊗ₒ Y'))) :
    A.knit h ((p.active.wl _ f).push x) =
      (q.active.wl _ (A.spin j f)).push (A.knit h x) := by
  simp only [Active.wl, Mor.seq_push, tBraid_inv]
  exact (A.knit_braid h.symm _).trans (congrArg _
    ((A.knit_wr h.symm _ f).trans (congrArg _ (A.knit_braid h x))))

theorem separated (quiet : p.ten.Quiet) (d : Disjoint (B.loc i) (B.loc j))
    (x : p.sys.pred (K.bat i ⊗ₒ X))
    (f : Mor (F (K.bat j ⊗ₒ Y)) (F (K.bat j ⊗ₒ Y'))) :
    (q.active.wl X (A.spin j f)).push (q.sys.ten.cyl _ (A.close i x)) ≤
      q.sys.ten.cyl _ (A.close i x) := by
  obtain ⟨k, h⟩ := B.exists_split d
  rw [← A.knit_cyl h x Y, ← A.knit_cyl h x Y', ← knit_wl]
  exact A.knit_mono h (quiet x f)

end OAI.NumberTheory.Langlands.WireSys.Amplifier
