module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Relay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.House
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Cable spectator steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith


open scoped Ac

namespace Wing

open CategoryTheory.Langlands

variable {R S T : Arith} {W : Ac} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}

def copy (A : R.Bundle) (i : IsoA (R.η A.obj) A.gen) : R.Bundle := { A with iso := i }

theorem copy_map (A B : R.Bundle) {i j} (x : i = A.iso) (y : j = B.iso) (f) :
    (copy A i).map (copy B j) f = A.map B f := by cases x; cases y; rfl

theorem copy_tensor (A B : R.Bundle) {i} (x : i = A.iso) :
    ((copy A i).tensor B).iso = (A.tensor B).iso := by cases x; rfl

theorem seq_gen {m : AddMap R S} {n : AddMap S T}
    (M : m.Mover F G) (N : n.Mover G H) (A : R.Bundle) (P) :
    (M.seq N).gen A P = n.g.map (M.gen A P) ≫ₐ N.gen (m.bundle A) P := by
  unfold AddMap.Mover.gen
  erw [← n.bundle_map, Bundle.map_seq_map]
  exact copy_map (n.bundle (m.bundle (A.tensor (F.bundle P))))
    ((n.bundle (m.bundle A)).tensor (H.bundle P)) (m.seq_bundle_iso n _)
    (copy_tensor (i := ((m.seq n).bundle A).iso) (n.bundle (m.bundle A)) (H.bundle P) (m.seq_bundle_iso n A)) _

private theorem swap (A B C : R.Bundle) :
    ((A.tensor B).tensor C).map ((A.tensor C).tensor B)
      (tSwapRight A.obj B.obj C.obj).hom = (tSwapRight A.gen B.gen C.gen).hom := by
  rw [tSwapRight_hom, tSwapRight_hom]
  erw [Bundle.map_seq _ ((B.tensor A).tensor C),
    Bundle.map_seq _ (B.tensor (A.tensor C)), Bundle.map_tBraid_hom,
    Bundle.map_tAssoc_hom]
  erw [Bundle.map_tensor, Bundle.map_tBraid_hom, Bundle.map_aid]
  rfl

theorem shift_iso (A : R.Bundle) (v : Place R) (r : ℝ) :
    ((v.addShift r).bundle A).iso = (A.shift v r).iso :=
  eq_of_heq ((show ∀ {X Y : R.Bundle}, X = Y → X.iso ≍ Y.iso from
    fun h => by cases h; rfl) (v.addShift_bundle r A))

private theorem shift_swap (A B : R.Bundle) (v : Place R) (r : ℝ) :
    ((A.tensor B).shift v r).map ((A.shift v r).tensor B)
      (tSwapRight A.obj B.obj (v.line r)).hom = aid _ := by
  unfold Bundle.shift
  rw [Bundle.map_from_reframe]
  let V := v.lineBundle r
  erw [show (tSwapRight A.obj B.obj V.obj).hom =
    (tSwapRight A.obj B.obj V.obj).hom ≫ₐ aid _ ⊗ₐ aid _ by simp,
    Bundle.map_seq _ ((A.tensor V).tensor B),
    swap, Bundle.map_tensor, Bundle.map_to_reframe,
    Bundle.map_aid, Bundle.map_aid, Mor.aid_seq, tSwapRight_unit, IsoA.inv_hom]
  rfl

theorem shift_gen (A : R.Bundle) (v : Place R) (r : ℝ) (P) :
    (v.shiftMover r F).gen A P = aid _ :=
  (copy_map ((A.tensor (F.bundle P)).shift v r) ((A.shift v r).tensor (F.bundle P))
    (shift_iso _ v r)
    (copy_tensor (i := ((v.addShift r).bundle A).iso) (A.shift v r) (F.bundle P)
      (shift_iso A v r)) _).trans (shift_swap A (F.bundle P) v r)

def Tie {X : R.G} (a b : Cable X) (f : Mor a.B.gen b.B.gen) : Prop :=
  ∃ i, a.Link b i ∧ i.hom = f

variable {X : R.G} {a b c : Cable X} {f : Mor a.B.gen b.B.gen}

theorem tie {i} (h : a.Link b i) : Tie a b i.hom := ⟨_,h,rfl⟩

theorem Tie.seq {g} (h : Tie a b f) (k : Tie b c g) : Tie a c (f ≫ₐ g) := by
  obtain ⟨i,u,rfl⟩ := h
  obtain ⟨j,v,rfl⟩ := k
  exact tie (u.trans v)

theorem Tie.refl (a : Cable X) : Tie a a (aid _) := tie (.refl a)

theorem Tie.atMap (h : Tie a b f) {g} (e : f = g) : Tie a b g := e ▸ h

theorem Tie.resp {a' b' : Cable X} {g : Mor a'.B.gen b'.B.gen} (h : Tie a b f)
    (u : a = a') (v : b = b') (e : f ≍ g) : Tie a' b' g := by
  cases u; cases v; cases e; exact h

open Relay

abbrev ride {X : W} (a : Station F X) (P : W) :=
  tensor F a (idle F P)

/-- Operations on station tags, along a given mover. -/
structure Hop {m : AddMap R S} (M : m.Mover F G) where
  tag {X : W} (a : Station F X) : RelA (G.bundle X).gen (m.bundle a.B).gen

namespace Hop

variable {m : AddMap R S} {M : m.Mover F G}

abbrev post (h : Hop M) {X : W} (a : Station F X) : Station G X :=
  ⟨m.bundle a.B, h.tag a⟩

structure Good (h : Hop M) : Prop where
  map {X : W} {a b : Station F X} {f : Mor a.B.gen b.B.gen} :
    Tie a b f → Tie (h.post a) (h.post b) (m.g.map f)
  plus {X Y : W} (a : Station F X) (b : Station F Y) :
    Tie (h.post (plus F a b)) (plus G (h.post a) (h.post b)) (m.g.bipIso ..).hom
  ride {X : W} (a : Station F X) (P : W) :
    Tie (h.post (ride a P)) (ride (h.post a) P) (M.gen a.B P)

/-- Prepend a station step. -/
abbrev seq {n : AddMap S T} {N : n.Mover G H}
    (h : Hop M) (k : Hop N) : Hop (M.seq N) :=
  ⟨fun a => k.tag (h.post a)⟩

theorem post_seq {n : AddMap S T} {N : n.Mover G H}
    (h : Hop M) (k : Hop N) {X} (a : Station F X) :
    (h.seq k).post a = k.post (h.post a) :=
  tweak (i := ((m.seq n).bundle a.B).iso) (n.bundle (m.bundle a.B)) (m.seq_bundle_iso n _) rfl

theorem Good.seq {n : AddMap S T} {N : n.Mover G H}
    {h : Hop M} {k : Hop N} (r : h.Good) (s : k.Good) :
    (h.seq k).Good where
  map e := (s.map (r.map e)).resp (post_seq ..).symm (post_seq ..).symm HEq.rfl
  plus a b := by
    refine ((s.map (r.plus a b)).seq (s.plus ..)).resp (post_seq ..).symm
      (by rw [post_seq, post_seq]) ?_
    exact heq_of_eq (by erw [AF.seq_bipIso]; rfl)
  ride a p :=
    ((s.map (r.ride a p)).seq (s.ride ..)).resp (post_seq ..).symm
      (by rw [post_seq]) (heq_of_eq (seq_gen ..).symm)

abbrev based (m : BasedTMap F G) : Hop m.mover :=
  ⟨fun a => (send m a).tag⟩

theorem good_based (m : BasedTMap F G) : (based m).Good where
  map := by
    rintro _ _ _ _ ⟨i,h,rfl⟩
    exact tie (link_send m h)
  plus a b := tie (send_plus m a b)
  ride a p := by
    refine (tie ((send_tensor m a (idle F p)).symm.trans
      (link_tensor (.refl _) (send_idle m p)))).atMap ?_
    symm
    unfold AddMap.Mover.gen
    erw [Bundle.map_seq _ ((m.bundle a.B).tensor (m.bundle (F.bundle p))),
      m.mul_inv, Bundle.map_tensor, Bundle.map_aid, ← m.giso_hom]
    rfl

abbrev charge (v : Place R) (r : ℝ) : Hop (v.shiftMover (r/v.weight) F) :=
  ⟨fun a => a.tag⟩

theorem post_charge (v : Place R) (r : ℝ) {X} (a : Station F X) :
    (charge v r).post a = a.charge v r :=
  tweak (i := ((v.addShift _).bundle a.B).iso) (a.B.shift v _) (shift_iso ..) rfl

theorem good_charge (v : Place R) (r : ℝ) : (charge (F := F) v r).Good where
  map := by
    rintro _ _ _ _ ⟨i,h,rfl⟩
    exact (tie (h.charge v r)).resp (post_charge ..).symm (post_charge ..).symm HEq.rfl
  plus a b := by
    have h : ((plus F a b).charge v r).Link (plus F (a.charge v r) (b.charge v r)) (.refl _) :=
      (Cable.charge_plus v a b r).via ((Relay.f F).bipIso ..).symm
    exact (tie h).resp (post_charge ..).symm (by rw [post_charge, post_charge])
      (heq_of_eq (by erw [AF.id_bipIso]; rfl))
  ride a p := by
    have j : ((ride a p).charge v r).Link
        (tensor F (a.charge v r) ((idle F p).charge v 0)) (.refl _) := by
      have t := Cable.charge_tensor v a (idle F p) r 0
      rw [add_zero] at t
      exact t.via ((Relay.f F).mul ..)
    have h := j.trans (link_tensor (.refl _) (Cable.charge_zero v (idle F p)))
    refine (tie h).resp (post_charge ..).symm (by rw [post_charge])
      (heq_of_eq ?_)
    rw [shift_gen]
    simp
    rfl

end Hop

end Wing

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
