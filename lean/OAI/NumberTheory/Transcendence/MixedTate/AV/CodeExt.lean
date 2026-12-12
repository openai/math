module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeRep
import OAI.NumberTheory.Transcendence.MixedTate.AV.LocalExtension

/-!
# Representability; extensions from multiplicative codes

A Zariski locally trivial code on X is represented by a torsor.
If X is an algebraic group and we're given a commutative associative
law on the code, this constructs a group extension.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {A G E : AGp S} {X Y : SFT S}
variable {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} {s' : S.pt R'}

namespace Code

lemma ZLT.exists_rep [IsLocallyNoetherian S] {c : G.Code X} (h : c.ZLT) :
    ∃ T, Nonempty (c.Rep T) := by
  let F : LocalTorsor G X :=
    { pt s := X.pt s × G.pt s
      map φ z := (z.1.map φ, c.val φ rfl z.1 + G.map φ rfl z.2)
      proj := Prod.fst
      proj_map _ _ := rfl
      act z g := (z.1,z.2+g)
      map_act _ _ _ := by simp [add_assoc]
      act_zero _ := by simp
      act_act _ _ _ := by simp [add_assoc]
      proj_act _ _ := rfl
      inj _ := fun _ _ e => add_left_cancel (congrArg Prod.snd e)
      transitive := fun {_ _ _ _ y y'} e => ⟨y'.2-y.2, Prod.ext e (add_sub_cancel ..)⟩ }
  have hs : F.HasSections := by
    intro x
    obtain ⟨U,hx,a,ha⟩ := h x
    refine ⟨U,hx,⟨⟨fun y => ((X.openImm U).pt y, a.val y), ?_, fun _ => rfl⟩⟩⟩
    intro _ _ _ _ _ _ _ y φ
    exact Prod.ext (SFT.Hom.pt_map ..) ((a.d_eq _).mp ha φ rfl y)
  obtain ⟨M⟩ := F.representable hs
  refine ⟨M.T,⟨⟨⟨fun y => (M.coord y).2⟩,(Cochain.d_eq ..).mpr ?_,
    fun y g => congrArg Prod.snd (M.coord_act y g)⟩⟩⟩
  intro R R' _ _ _ _ s s' φ e y
  subst s'
  rw [pull_val, ← M.proj_coord]
  exact congrArg Prod.snd (M.coord_map y φ)

/-- Represented by an extension. -/
structure ExtRep (c : G.Code A.alg) (i : G ⟶ E) (p : E ⟶ A) where
  seq : Extension i p
  t : G.Cochain E.alg
  sec : t.d = c.pull p.alg
  act' {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : E.pt s) (g : G.pt s) :
    t.val (E.rawEquiv _ (y + i.pt s g)) = t.val (E.rawEquiv _ y) + g

namespace ExtRep

variable {c : G.Code A.alg} {i : G ⟶ E} {p : E ⟶ A}
    (r : c.ExtRep i p)

def rep : c.Rep r.seq.torsor :=
  ⟨r.t,r.sec,by
    intro R _ _ s y g
    simpa using! r.act' ((E.rawEquiv _).symm y) g⟩

lemma zlt [IsLocallyNoetherian S] (r : c.ExtRep i p) : c.ZLT := r.rep.zlt

/-- Coordinate function on group points. -/
def val (y : E.pt s) : G.pt s := r.t.val (E.rawEquiv _ y)

@[simp] lemma act (y : E.pt s) (g : G.pt s) : r.val (y + i.pt s g) = r.val y + g := r.act' ..

lemma val_map (φ : R →+* R') (h : s.map φ = s') (y : E.pt s) :
    r.val (E.map φ h y) = c.val φ h (A.rawEquiv _ (p.pt s y)) + G.map φ h (r.val y) := by
  simpa [transferPt_rawEquiv, val] using (r.t.d_eq _).mp r.sec φ h (E.rawEquiv _ y)

lemma ext_pt {y z : E.pt s} (e : p.pt s y = p.pt s z) (f : r.val y = r.val z) : y = z := by
  obtain ⟨g,hg⟩ := (r.seq.exact s (y-z)).mp (by simp [e])
  have : y = z + i.pt s g := by simp [hg]
  rw [this, act] at f
  simp at f
  simpa [f] using this

lemma exists_pt (x : A.pt s) (g : G.pt s) :
    ∃ y, p.pt s y = x ∧ r.val y = g := by
  obtain ⟨y,rfl⟩ := r.seq.surj _ x
  exact ⟨y + i.pt s (g - r.val y), by simp [r.seq.zero_pt, -map_sub]⟩

def pt (x : A.pt s) (g : G.pt s) : E.pt s := (r.exists_pt x g).choose

@[simp] lemma p_pt (x : A.pt s) (g : G.pt s) : p.pt s (r.pt x g) = x :=
  (r.exists_pt x g).choose_spec.1

@[simp] lemma val_pt (x : A.pt s) (g : G.pt s) : r.val (r.pt x g) = g :=
  (r.exists_pt x g).choose_spec.2

@[simp] lemma pt_eta (y : E.pt s) : r.pt (p.pt s y) (r.val y) = y :=
  r.ext_pt (by simp) (by simp)

@[simp] lemma pt_act (x : A.pt s) (g g' : G.pt s) :
    r.pt x g + i.pt s g' = r.pt x (g+g') :=
  r.ext_pt (by simp [r.seq.zero_pt]) (by simp)

lemma map_pt (φ : R →+* R') (h : s.map φ = s') (x : A.pt s) (g : G.pt s) :
    E.map φ h (r.pt x g) =
      r.pt (A.map φ h x) (c.val φ h (A.rawEquiv _ x) + G.map φ h g) :=
  r.ext_pt (by simp) (by simp [val_map])

variable [IsLocallyNoetherian S]

lemma exists_lift (g : Y ⟶ A.alg) {b : G.Cochain Y} (h : b.d = c.pull g) :
    ∃ f : Y ⟶ E.alg, f ≫ p.alg = g ∧ r.t.pull f = b := r.rep.exists_lift g h

lemma exists_lift_pt (g : Y ⟶ A.alg) {b : G.Cochain Y} (h : b.d = c.pull g) :
    ∃ f : Y ⟶ E.alg, ∀ {R : Type} [CommRing R] [IsLocalRing R]
      {s : S.pt R} (x : Y.pt s), E.run f x = r.pt (A.run g x) (b.val x) := by
  obtain ⟨f,rfl,rfl⟩ := r.exists_lift g h
  refine ⟨f, fun x => r.ext_pt (by simp [run]) (by simp; simp [val,raw_run])⟩

end ExtRep

end Code

lemma Extension.exists_code {i : G ⟶ E} {p : E ⟶ A} (h : Extension i p) :
    ∃ c : G.Code A.alg, Nonempty (c.ExtRep i p) := by
  obtain ⟨c,⟨r⟩⟩ := h.torsor.exists_code
  exact ⟨c,⟨⟨h,r.t,r.sec,fun y g => by simpa [torsor] using r.act (E.rawEquiv _ y) g⟩⟩⟩

section

variable (A : AGp S)

/-- Ordered pair (as a point of the algebraic square). -/
def duo (x y : A.pt s) : (A.alg.prod A.alg).pt s :=
  SFT.pairPt (A.rawEquiv _ x) (A.rawEquiv _ y)

omit [IsLocalRing R] [IsLocalRing R'] in
lemma transfer_duo (φ : R →+* R') (h : s.map φ = s') (x y : A.pt s) :
    transferPt _ φ h (A.duo x y) = A.duo (A.map φ h x) (A.map φ h y) := by
  subst s'; simp [transferPt_rfl,duo,map_rawEquiv,SFT.map_pairPt]

end

def Cochain.binary (b : G.Cochain (A.alg.prod A.alg)) (x y : A.pt s) : G.pt s :=
  b.val (A.duo x y)

namespace Code

/-- Defect of multiplicativity. -/
def defect (c : G.Code A.alg) : G.Code (A.alg.prod A.alg) :=
  c.pull A.addHom - c.pull (SFT.fst _ _) - c.pull (SFT.snd _ _)

lemma ZLT.defect [IsLocallyNoetherian S] {c : G.Code A.alg} (h : c.ZLT) : c.defect.ZLT :=
  ((h.pull _).sub (h.pull _)).sub (h.pull _)

structure IsLaw (c : G.Code A.alg) (b : G.Cochain (A.alg.prod A.alg)) : Prop where
  sec : b.d = c.defect
  comm {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x y : A.pt s) :
    b.binary x y = b.binary y x
  assoc {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x y z : A.pt s) :
    b.binary x y + b.binary (x+y) z = b.binary y z + b.binary x (y+z)

namespace IsLaw

variable {c : G.Code A.alg} {b : G.Cochain (A.alg.prod A.alg)} (L : c.IsLaw b)

section
include L

lemma zero_arg (x : A.pt s) : b.binary 0 x = b.binary 0 (0 : A.pt s) := by
  simpa using (L.assoc 0 0 x).symm

lemma arg_zero (x : A.pt s) : b.binary x 0 = b.binary 0 (0 : A.pt s) := by
  rw [L.comm, L.zero_arg]

lemma map (φ : R →+* R') (h : s.map φ = s') (x y : A.pt s) :
    b.binary (A.map φ h x) (A.map φ h y) =
      c.val φ h (A.rawEquiv _ (x+y)) -
      c.val φ h (A.rawEquiv _ x) - c.val φ h (A.rawEquiv _ y) +
      G.map φ h (b.binary x y) := by
  rw [Cochain.binary, ← transfer_duo, b.move, L.sec]
  simp [defect,Cochain.binary,duo]

end

@[ext] private structure Pair (L : c.IsLaw b) (s : S.pt R) where
  x : A.pt s
  u : G.pt s

private instance : Zero (Pair L s) := ⟨⟨0,-b.binary (0 : A.pt s) 0⟩⟩

private instance : Add (Pair L s) :=
  ⟨fun P Q => ⟨P.x + Q.x, P.u + Q.u + b.binary P.x Q.x⟩⟩

private instance : Neg (Pair L s) :=
  ⟨fun P => ⟨-P.x, -b.binary (0 : A.pt s) 0 - b.binary (-P.x) P.x - P.u⟩⟩

private lemma x_add (P Q : Pair L s) : (P+Q).x = P.x + Q.x := rfl

private lemma u_add (P Q : Pair L s) :
    (P+Q).u = P.u + Q.u + b.binary P.x Q.x := rfl

private lemma x_zero : (0 : Pair L s).x = 0 := rfl

private lemma u_zero : (0 : Pair L s).u = -b.binary (0 : A.pt s) 0 := rfl

private instance : AddCommGroup (Pair L s) where
  add_assoc P Q V := Pair.ext (add_assoc P.x Q.x V.x) (by
    simp only [u_add,x_add]
    rw [eq_sub_iff_add_eq.mpr (L.assoc P.x Q.x V.x)]
    abel)
  zero_add P := Pair.ext (zero_add P.x) (by rw [u_add,u_zero,x_zero,L.zero_arg P.x]; abel)
  add_zero P := Pair.ext (add_zero P.x) (by rw [u_add,u_zero,x_zero,L.arg_zero P.x]; abel)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm P Q := Pair.ext (add_comm P.x Q.x) (by rw [u_add,u_add,L.comm,add_comm P.u])
  neg_add_cancel P := Pair.ext (neg_add_cancel P.x) (by
    change -_ - b.binary (-P.x) P.x - P.u + P.u + b.binary (-P.x) P.x = -_
    rw [sub_add_cancel, sub_add_cancel])

private def transfer (φ : R →+* R') : Pair L s →+ Pair L (s.map φ) :=
  AddMonoidHom.mk'
    (fun P => ⟨A.map φ rfl P.x, c.val φ rfl (A.rawEquiv _ P.x) + G.map φ rfl P.u⟩)
    (fun P Q => Pair.ext (map_add (A.map φ rfl) P.x Q.x) (by
      simp only [u_add,x_add,map_add,L.map]
      abel))

private def inj (s : S.pt R) : G.pt s →+ Pair L s :=
  AddMonoidHom.mk' (fun g => ⟨0,g - b.binary (0 : A.pt s) 0⟩)
    (fun g h => Pair.ext (zero_add _).symm (by simp only [u_add]; abel))

private lemma u_act (P : Pair L s) (g : G.pt s) :
    (P + inj L s g).u = P.u + g := by
  change P.u + (g - b.binary (0 : A.pt s) 0) + b.binary P.x 0 = _
  rw [L.arg_zero P.x]; abel

@[implicit_reducible] private def localExtension : LocalExtension G A where
  pt := Pair L
  grp _ := inferInstance
  map := transfer L
  ι := inj L
  π _ := AddMonoidHom.mk' Pair.x (fun _ _ => rfl)
  ι_map := by
    intro R R' _ _ _ _ s φ g
    apply Pair.ext (map_zero (A.map φ rfl (s := s))).symm
    change G.map φ rfl g - _ =
      c.val φ rfl (A.rawEquiv _ 0) + G.map φ rfl (g - _)
    have h := L.map φ rfl (0 : A.pt s) 0
    rw [map_zero,add_zero] at h
    rw [h,map_sub]; abel
  π_map _ _ := rfl
  inj _ := fun _ _ h => sub_left_inj.mp (congrArg Pair.u h)
  exact s P := by
    change P.x = 0 ↔ ∃ g, inj L s g = P
    exact ⟨fun e => ⟨P.u + b.binary (0 : A.pt s) 0,
      Pair.ext e.symm (add_sub_cancel_right ..)⟩, by rintro ⟨g,rfl⟩; rfl⟩

variable [IsLocallyNoetherian S]

private lemma hasSections (hc : c.ZLT) : L.localExtension.HasSections := by
  intro x
  obtain ⟨U,hx,a,ha⟩ := hc x
  refine ⟨U,hx,⟨⟨fun y => ⟨A.run (A.alg.openImm U) y, a.val y⟩, ?_,fun _ => raw_run ..⟩⟩⟩
  intro _ _ _ _ _ _ _ y φ
  refine Pair.ext (run_map ..) ?_
  change a.val _ = c.val _ _ (A.rawEquiv _ (A.run _ y)) + _
  rw [raw_run]
  exact (a.d_eq _).mp ha φ rfl y

end IsLaw

namespace ExtRep

variable {c : G.Code A.alg} {i : G ⟶ E} {p : E ⟶ A}

/-- The addition law in coordinates has correction term b. -/
def Multiplies (r : c.ExtRep i p) (b : G.Cochain (A.alg.prod A.alg)) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y z : E.pt s),
    r.val (y+z) = r.val y + r.val z + b.binary (p.pt s y) (p.pt s z)

variable {r : c.ExtRep i p} {b : G.Cochain (A.alg.prod A.alg)}

lemma Multiplies.add_pt (h : r.Multiplies b) (x x' : A.pt s) (g g' : G.pt s) :
    r.pt x g + r.pt x' g' = r.pt (x+x') (g+g' + b.binary x x') :=
  r.ext_pt (by simp) (by simp [h _ _])

lemma Multiplies.zero (h : r.Multiplies b) :
    r.val (0 : E.pt s) = -b.binary (0 : A.pt s) 0 := by
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_assoc] using (h (0 : E.pt s) 0).symm

lemma Multiplies.ι (h : r.Multiplies b) (g : G.pt s) :
    r.val (i.pt s g) = -b.binary (0 : A.pt s) 0 + g := by
  rw [← h.zero, ← act, zero_add]

end ExtRep

open IsLaw

lemma IsLaw.exists_extRep [IsLocallyNoetherian S] {c : G.Code A.alg}
    {b : G.Cochain (A.alg.prod A.alg)} (L : c.IsLaw b) (hc : c.ZLT) :
    ∃ (E : AGp S) (i : G ⟶ E) (p : E ⟶ A) (r : c.ExtRep i p), r.Multiplies b := by
  obtain ⟨M⟩ := L.localExtension.representable (L.hasSections hc)
  let t : G.Cochain M.group.alg :=
    ⟨fun y => Pair.u (M.coord ((M.group.rawEquiv _).symm y))⟩
  have ht {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (y : M.group.pt s) :
      t.val (M.group.rawEquiv _ y) = Pair.u (M.coord y) := by simp [t]
  have sec : t.d = c.pull M.p.alg := by
    apply (t.d_eq _).mpr
    intro R R' _ _ _ _ s s' φ e y
    subst s'
    obtain ⟨y,rfl⟩ := (M.group.rawEquiv s).surjective y
    rw [transferPt_rawEquiv,ht,ht,M.coord_map]
    simp [M.p_pt]
    rfl
  let r : c.ExtRep M.i M.p :=
    ⟨M.seq,t,sec,fun y g => by
      rw [ht,ht,map_add,M.coord_i]
      exact u_act ..⟩
  refine ⟨_,_,_,r,fun y z => ?_⟩
  simp [r,ExtRep.val,ht,M.p_pt]
  rfl

end Code

end OAI.NumberTheory.Transcendence.AGp
