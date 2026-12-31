module

public import OAI.NumberTheory.Langlands.DG.Quasi
public import OAI.NumberTheory.Langlands.DG.Chain.GrSplit
public import OAI.NumberTheory.Langlands.DG.ArrowDisk
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Host

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Disk

open Shape

variable {n : ℤ}

section
variable {A B C : Ch} {f : Chain A B} {g : Chain B C}

lemma disk_quasi (s : Function.Surjective f) (q : f.QuasiIso) : f.DiskLift n := by
  obtain ⟨_,d,t⟩ := f.split_surj s
  exact Chain.diskLift_of (fun _ e => ⟨_,d e,t _⟩) (q n).surjective (q _).injective

lemma disk_bij (h : Function.Bijective f) : f.DiskLift n :=
  disk_quasi h.surjective (f.quasiIso_of_bijective h)

lemma disk_comp (s : f.DiskLift n) (t : g.DiskLift n) : (g.comp f).DiskLift n := by
  intro a c da d dc w
  obtain ⟨b,db,e,p⟩ := t (f a) c (f.deg da) (by rw [f.d,d,map_zero]) dc w
  obtain ⟨x,dx,v,u⟩ := s a b da d db e.symm
  exact ⟨x,dx,v,(congrArg g u).trans p⟩

lemma disk_cancel (h : Function.Injective g) (t : (g.comp f).DiskLift n) :
    f.DiskLift n := by
  intro a b da d db w
  obtain ⟨x,dx,e,u⟩ := t a (g b) da d (g.deg db) ((congrArg g w).trans (g.d b).symm)
  exact ⟨x,dx,e,h u⟩
end

/-- Testing relative transformations in one degree. -/
def Disk {C D : DGCat} (F : Strict C D) (x y : C.Obj) (n : ℤ) : Prop :=
  (@F.map x y).DiskLift n

lemma Disk.comp {A B C : DGCat} {F : Strict A B} {G : Strict B C} {x y : A.Obj}
    (f : Disk F x y n) (g : Disk G (F.obj x) (F.obj y) n) :
    Disk (G.comp F) x y n :=
  disk_comp f g

lemma Disk.cancel {A B C : DGCat} {F : Strict A B} {G : Strict B C} {x y : A.Obj}
    (h : Disk (G.comp F) x y n) (i : ∀ {x y}, Function.Injective (@G.map x y)) :
    Disk F x y n :=
  disk_cancel (f := @F.map x y) (g := G.map) i h

lemma disk_triv {A B : DGCat} {F : Strict A B} (h : F.TrivFib) (x y : A.Obj) :
    Disk F x y n :=
  disk_quasi (h.1.surj x y) (h.2.1 x y)

variable {K : Shape} {D : DGCat}

lemma disk_point (i : K.Obj) (x y : Diag K D) (h : Disk (vert D i) x y n) :
    Disk ((one.atVertex i).pull D) x y n := by
  apply Disk.cancel (G := vert D one.v)
  · rw [Hom.vert_pull]; exact h
  · exact @one.map_injective D

lemma disk_marks (M : K.Marks) (x y : Diag M.add D) :
    Disk (M.incl.pull D) x y n :=
  disk_bij (M.bijective x y)

lemma disk_tip (G : Graph) (b i : Bool) (x y : Diag (Tip.roof G b) D)
    (h : Disk (vert _ i) ((Tip.read G b D).obj x) ((Tip.read G b D).obj y) n) :
    Disk ((Tip.along G b i).pull D) x y n := by
  rw [← Tip.vert_read]
  exact Disk.comp (disk_bij (Tip.bijective G b x y)) h

end Disk

section Obstruction

variable {D : DGCat} [Stable D] {n : ℤ}

lemma target_disk {x y : Diag arrow D}
    (h : ∀ Z (g : y.ob true ⟶ Z), D.triCat.tri y.arr g → ∀ f : (D.shift (x.ob false) (-n)).obj ⟶ Z, f = 0) :
    Disk (vert D true) x y n := by
  obtain ⟨c⟩ := Stable.cone y.arrZ
  apply arrow.disk_target c
  have z := h c.obj _ c.tri
  let e := (D.shift (x.ob false) (-n)).source c.obj
  exact ⟨fun _ _ => e.injective ((z _).trans (z _).symm)⟩

lemma source_disk {x y : Diag arrow D}
    (h : ∀ Z (g : x.ob true ⟶ Z), D.triCat.tri x.arr g → ∀ f : Z ⟶ (D.shift (y.ob true) (n+1)).obj, f = 0) :
    Disk (vert D false) x y n := by
  obtain ⟨c⟩ := Stable.cone x.arrZ
  apply arrow.disk_source c
  have z := h c.obj _ c.tri
  let e := (D.shift (y.ob true) (n+1)).target c.obj
  exact ⟨fun _ _ => e.injective ((z _).trans (z _).symm)⟩

lemma up_disk {x y : Diag arrow (seq ⤇ D)}
    (a : seq.IsColim x.arr) (b : seq.IsColim y.arr) :
    Disk (vert _ false) x y n := by
  refine source_disk fun _ _ t => ?_
  exact ((seq.isColim_iff t).mp a).2 _
    (((seq ⤇ D).shift _ _).stable_iff seq.stable_isConst |>.mpr b.isConst)

lemma down_disk {x y : Diag arrow (twr ⤇ D)}
    (a : twr.IsLim x.arr) (b : twr.IsLim y.arr) :
    Disk (vert _ true) x y n := by
  refine target_disk fun _ _ t => ?_
  exact ((twr.isLim_iff' t).mp b).2 _
    (((twr ⤇ D).shift _ _).stable_iff twr.stable_isConst |>.mpr a.isConst)

end Obstruction

section TileDisk

variable {B : SealBase} {s : Seal B}
  {D : DGCat.{0}} [Stable D] {F G : Enh s.S D} {n : ℤ}

lemma cut_disk (o : s.Orth F G) (hn : n ≤ 0)
    {i c} {x : Diag arrow s.S} (h : Cut (s.price i) c x) :
    Disk (vert _ true) (F.comp x) (G.comp x) n := by
  apply target_disk
  intro Z g t
  obtain ⟨a,Y,k,u,b⟩ := h
  rw [arr_comp] at t
  obtain ⟨e,_⟩ := (G.exact u).cone_iso t
  exact zero_transfer ((F.shiftIso (-n)).app (x.ob false)) e
    (o i (high_shift a (neg_nonneg.mpr hn)) b)

theorem tile_disk {m : Seal.Mode} (c : ∀ i, m.Complete (s.price i))
    (a : s.Echo m F) (b : s.Echo m G) (o : s.Orth F G)
    (hn : n ≤ 0)
    (t : Tile B.I m) (x : Diag t.cell s.S) (h : Allow s.price t x) :
    Disk (t.incl.pull D) (F.comp x) (G.comp x) n := by
  cases t with
  | mark => exact disk_marks Invert.marks _ _
  | cut => exact disk_point (K := arrow) true _ _ (cut_disk o hn h)
  | up u =>
    obtain ⟨_,h⟩ := h
    refine disk_tip seqGraph true false _ _ ?_
    rw [Tip.read_comp,Tip.read_comp]
    exact up_disk (send_up c a u h) (send_up c b u h)
  | down u =>
    obtain ⟨_,h⟩ := h
    refine disk_tip twrGraph false true _ _ ?_
    rw [Tip.read_comp,Tip.read_comp]
    exact down_disk (send_down c a u h) (send_down c b u h)

end TileDisk

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
