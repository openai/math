module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Kick

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program cpx

namespace Cue

/-- Reversal-window equation on matrix representatives gives the
corresponding packet equation. -/
lemma back {J : Type} [Fintype J] {s p x : e.Packet} {q : J → e.Packet}
    (f : s ⟶ p) (g : ∀ j, q j ⟶ p)
    (a : Compatible x s) (b : Compatible x p) (w : ∀ j, Compatible x (q j))
    {v} {z : ∀ j, Shot M (pair (w j)).val.box}
    (hv : e.program.Go false 1 (pair a).val v)
    (hz : ∀ j, e.program.Go false 1 (pair (w j)).val (z j))
    (h : e.program.Go true 1 (pair b).val
      (v.seq ((e.program.rep f).wl _) -
       ∑ j, (z j).seq ((e.program.rep (g j)).wl _))) :
    ∑ j, e.program.arrow e.unit _ (z j) ≫ whisk (w j) b (g j) =
      e.program.arrow e.unit _ v ≫ whisk a b f := by
  have h := e.program.arrow_zero e.unit (pair b) h
  rw [map_sub,sub_eq_zero,map_sum] at h
  exact ((e.program.arrow_comp (p := e.unit) hv (whisk_go a b (e.program.go_rep f))).trans
    (h.trans (Finset.sum_congr rfl (fun j _ =>
      (e.program.arrow_comp (p := e.unit) (hz j)
        (whisk_go (w j) b (e.program.go_rep (g j)))).symm)))).symm

variable {X : (cpx e.Packet).Obj} {s : Word e} {f : ∀ i, s.pkt ⟶ X.cell i}

lemma solution {x}
    (a : Compatible x s.pkt) (D : ∀ i, Compatible x (X.cell i)) (h : Cycle X 0 s.pkt f)
    (v : e.unit ⟶ pair a)
    (z : ∀ j, e.unit ⟶ pair (D (cell X 1 j)))
    (t : ∀ k, ∑ j, z j ≫ whisk (D (cell X 1 j)) (D (cell X 0 k))
          (X.d (cell X 1 j) (cell X 0 k)) =
        v ≫ whisk a (D _) (f (cell X 0 k))) :
    Boundary (twirl D) 0 e.unit (fun i => v ≫ whisk a (D i) (f i)) := by
  have en (n) : Enumerates (twirl D) n (cell X n) :=
    let w := enumeration X n
    ⟨w.inj,w.shift,w.all⟩
  have Y := ((twirl_cycle D a h).pre v)
  obtain ⟨q,m,w⟩ := (en 1).expand z
  refine ⟨q,m,(m.eqn Y.zero (en 1) (en 0)).mpr ?_⟩
  intro k
  simp only [w]
  exact t k

lemma rebound [RoofLaw] {flat} {c : Course e} (a : c.Basics flat) (b : e.Basic)
    (h : Cycle X 0 s.pkt f) (w : (cue X s f).Reversed e flat) :
    Pass (fun f => W c f) X s.pkt f := by
  obtain ⟨A,o,t⟩ := owns_family _ (fun i => own (X.cell i))
  obtain ⟨r,tr,dr⟩ := supported_family (fun i : X.idx.el × X.idx.el => X.d i.1 i.2)
  obtain ⟨r',tr',dr'⟩ := supported_family f
  obtain ⟨p,k,n,⟨q,j,d,n',eu,w,sw,out⟩,ex,v,sv,z,sz,eq⟩ :=
    w _ (s.own.join o) _ (thin_sup tr tr')
  let x : Word e := ⟨p,k⟩
  let u : Word e := ⟨q,j⟩
  replace n : Away e.st x.text _ := n
  replace n' : Away e.st u.text _ := n'
  have dx := n.of (.left _ _)
  have du := n'.of (.left _ _)
  have Xx (i) := x.compatible (n.of ((t i).trans (.right ..)))
  have Xu (i) := u.compatible (n'.of ((t i).trans (.right ..)))
  have sx := x.with_word s dx
  have ν := x.boot_pair s dx v a b ex sv
  have μ := u.boot_pair x d w a b eu sw
  refine Kick.pass b (u.with_word x d) h Xu Xx (u.with_word s du) sx ν ?_
    (r := r ⊔ r') (fun i => (dr' i).mono le_sup_right)
    (fun i k => (dr (i,k)).mono le_sup_left) μ (u.toPair_uses x w b d out)

  refine solution sx Xx h _ (fun j => e.program.arrow _ _ (z j)) (fun k => ?_)
  exact back _ _ sx (Xx _) (fun j => Xx (cell X 1 j)) ν.go sz (eq k)

end Cue

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
