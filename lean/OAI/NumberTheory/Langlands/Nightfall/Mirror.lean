module

public import OAI.NumberTheory.Langlands.Nocturne

/-!
# Reflection construction of window tensors

Assume:

* two tail local models and functors F, G on bundles/opposite bundles;
* an anti-equivalence r on torsion carrying bundle windows to the
  corresponding opposite windows with prefixes becoming tails;
* F windows are presenting; G windows covering.

Then the prefix product and the comparison are obtained, using
r to reflect all prefix structure across from the other side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Nightfall

open CategoryTheory.Langlands
open scoped Ac
open Depths

variable {C D B : Ac}
variable [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Abel D] [TauDepth D] [Measured D] [LocalCore D] [SemTensor D] [TailTensor D]
variable [Tensor B]

structure Mirror (F : TFun B (FB C)) (G : TFun B.op (FB D)) (r : AF C D.op)
    extends Reflection r where
  iso (d : ℝ) (A : B) :
    IsoA (red G d A.op).op (r (red F d A))
  nat (d : ℝ) {A A'} (f : Mor A A') :
    (iso d A).hom ≫ₐ r.map ((red F d).map f) =
      ((red G d).map f.op).op ≫ₐ (iso d A').hom
  lift {d e : ℝ} (h : d ≤ e) (A : B) :
    (iso d A).hom ≫ₐ r.map (up (F A) h) =
      (down (G A.op) h).op ≫ₐ (iso e A).hom
  canopy (d : ℝ) : Canopy (Killed d) (red F d).toAF
  cover (d : ℝ) (Y : D) (hy : Killed d Y) :
    ∃ A : B, ∃ q : Mor (red G d A.op) Y, q.Epic

namespace Mirror

variable {F : TFun B (FB C)} {G : TFun B.op (FB D)} {r : AF C D.op}
  (s : Mirror F G r)

open AF.Token

def token (d : ℝ) (A : B) : r.Token := ⟨_,_,s.iso d A⟩

theorem rel_map (d : ℝ) {A A'} (f : Mor A A') :
    Rel (s.token d A) (s.token d A') ((red F d).map f) ((red G d).map f.op).op :=
  s.nat d f

theorem rel_up {d e : ℝ} (h : d ≤ e) (A : B) :
    Rel (s.token d A) (s.token e A) (up (F A) h) (down (G A.op) h).op :=
  s.lift h A

def moonIso (d : ℝ) : IsoA (win d (winUnit D)).op (r (win d (winUnit C))) :=
  (one G d).symm.op.trans ((s.iso d _).trans (r.iso (one F d).symm))

-- use token.reframe
theorem moon_comm {d e : ℝ} (h : d ≤ e) :
    (s.moonIso d).hom ≫ₐ r.map (up _ h) =
      (down _ h).op ≫ₐ (s.moonIso e).hom := by
  have l : (one F d).inv ≫ₐ up (winUnit C) h = up (F (tUnit B)) h ≫ₐ (one F e).inv :=
    (up_nat F.unit.inv h).symm
  have k : (one G d).inv.op ≫ₐ (down (G (tUnit B).op) h).op =
      (down (winUnit D) h).op ≫ₐ (one G e).inv.op :=
    congrArg Mor.op (down_nat G.unit.inv h)
  change ((one G d).inv.op ≫ₐ (s.iso d _).hom ≫ₐ r.map (one F d).inv) ≫ₐ _ =
    _ ≫ₐ (one G e).inv.op ≫ₐ (s.iso e _).hom ≫ₐ r.map (one F e).inv
  rw [Mor.seq_assoc,Mor.seq_assoc,← r.map_seq,l,r.map_seq,
    ← Mor.seq_assoc (s.iso d _).hom,s.lift,Mor.seq_assoc,
    ← Mor.seq_assoc, k,Mor.seq_assoc]


def moon : Reflection.Moon r where
  iso := s.moonIso
  lift := s.moon_comm

theorem rel_unit (d : ℝ) :
    Rel (s.token d (tUnit B)) (s.moon.token d)
      (one F d).inv (one G d).hom.op := by
  unfold AF.Token.Rel
  change _ = _ ≫ₐ (one G d).inv.op ≫ₐ _ ≫ₐ _
  have h : (one G d).hom.op ≫ₐ (one G d).inv.op = aid _ :=
    (one G d).op.hom_inv
  erw [← Mor.seq_assoc,h,Mor.aid_seq]
  rfl

def delta (d : ℝ) (A A' : B) :=
  (s.token d (A ⊗ₒ A')).readIso (s.times (s.token d A) (s.token d A'))
    s.full s.faithful (((red G d).mul A.op A'.op).op)

theorem rel_delta (d : ℝ) (A A' : B) :
    Rel (s.token d (A ⊗ₒ A')) (s.times (s.token d A) (s.token d A'))
      (s.delta d A A').hom ((red G d).mul A.op A'.op).hom.op :=
  rel_readIso ..

section
variable {C D : Ac} [SemTensor C] [SemTensor D] (F : STFun C D)

theorem br (X Y : C) :
    (F.mul Y X).hom ≫ₐ F.map (tBraid X Y).inv =
      (tBraid (F X) (F Y)).inv ≫ₐ (F.mul X Y).hom := by
  apply (tBraid _ _).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← F.braid, Mor.seq_assoc, ← F.map_seq,
    IsoA.hom_inv, F.map_aid,Mor.seq_aid, ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]

theorem asc (X Y Z : C) :
    ((tAssoc _ _ _).inv ≫ₐ (F.mul X Y).hom ▷ₐ F Z) ≫ₐ
      (F.mul _ _).hom =
      (F X ◁ₐ (F.mul Y Z).hom ≫ₐ (F.mul _ _).hom) ≫ₐ F.map (tAssoc _ _ _).inv := by
  apply (tAssoc _ _ _).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq,
    ← Mor.seq_assoc (tAssoc _ _ _).hom, ← F.assoc]
  simp only [Mor.seq_assoc, ← F.map_seq,IsoA.hom_inv,F.map_aid,Mor.seq_aid]

end

def night (d : ℝ) : letI := s.star; Night (red F d).toAF :=
  letI := s.star
  { δ := s.delta d
    nat := fun {A B C D} f g =>
      ((s.rel_map d (f ⊗ₐ g)).seq (s.rel_delta d C D)).eq
        ((s.rel_delta d A B).seq (s.basis.rel_map (s.rel_map d f) (s.rel_map d g)))
        s.faithful (congrArg Mor.op ((red G d).mul_nat f.op g.op).symm)
    braid := fun A B =>
      ((s.rel_map d _).seq (s.rel_delta d B A)).eq
        ((s.rel_delta d A B).seq (s.basis.rel_braid ..)) s.faithful
          (congrArg Mor.op (br (red G d) A.op B.op))
    assoc := fun A B C =>
      ((s.rel_delta d (A ⊗ₒ B) C).seq
        ((s.basis.rel_map (s.rel_delta d A B) (refl _)).seq (s.basis.rel_assoc ..))).eq
        ((s.rel_map d (tAssoc A B C).hom).seq
          ((s.rel_delta d A (B ⊗ₒ C)).seq (s.basis.rel_map (refl _) (s.rel_delta d B C))))
        s.faithful (congrArg Mor.op (asc (red G d) A.op B.op C.op)) }

theorem unit_aux (G : TFun B (FB D)) (d : ℝ) (A : B) :
    (winTail d (red G d A) ≫ₐ red G d A ◁ₐ (one G d).hom) ≫ₐ
      ((red G d).mul A _).hom = (red G d).map (tRUnit A).inv := by
  have h := red_unit G d A
  have k := congrArg (· ≫ₐ (red G d).map (tRUnit A).inv) h
  simpa only [Mor.seq_assoc, ← AF.map_seq,IsoA.hom_inv,AF.map_aid,
    Mor.seq_aid,Mor.aid_seq] using k

def horizon : letI := s.star; Horizon F :=
  letI := s.star
  { toPrefix := s.glow s.moon
    night := s.night
    unit := fun d A => by
      rw [s.glow_pref]
      exact ((s.rel_delta d A _).seq
        ((s.basis.rel_map (refl _) (s.rel_unit d)).seq (s.rel_pref s.moon d (s.token d A)))).eq
        (s.rel_map d _) s.faithful (congrArg Mor.op (unit_aux G d A.op))
    lift := fun h A B =>
      ((s.rel_up h (A ⊗ₒ B)).seq (s.rel_delta ..)).eq
        ((s.rel_delta ..).seq (s.basis.rel_map (s.rel_up h A) (s.rel_up h B))) s.faithful
        (congrArg Mor.op (red_down G h A.op B.op))
    canopy := s.canopy
    embed := fun d X hx => by
      obtain ⟨A,p,hp⟩ := s.cover _ _ (s.killed (x := r.token X) hx)
      exact ⟨A,s.canRead (r.token X) (s.token d A) p hp⟩ }

/-- The reflected prefix product `s.star` makes C a two-product model. -/
@[instance_reducible] def windowTensor : letI := s.star; WindowTensor C :=
  letI := s.star
  s.horizon.windowTensor

end Mirror
end OAI.NumberTheory.Langlands.Nightfall
