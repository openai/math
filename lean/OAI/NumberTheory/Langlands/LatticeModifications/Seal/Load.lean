module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Bearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Binds
public import OAI.NumberTheory.Langlands.DG.CommaKernel
public import OAI.NumberTheory.Langlands.DG.SeqTri
public import OAI.NumberTheory.Langlands.DG.SeqPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Relative
public import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Echo and negative kernels on a comma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG DG.Brand


set_option backward.isDefEq.lazyProjDelta false

open Limits

section

variable {A B E T : DGCat.{0}} [Stable A] [Stable B] [Stable E] [Stable T]


private def Free (E : DGCat.{0}) [Stable E] (x y : E.Obj) : Prop :=
  ∀ f : x ⟶ E.triCat.shift y (-1), f = 0

private lemma free_neg {x y : E.Obj} (n : E.NoNeg x y) : Free E x y :=
  fun _ => (E.noNeg_shift.mp n (-1) (by decide)).allEq _ _

private lemma kill {F : Enh A E} {G : Enh B E} {p : Enh T A} {q : Enh T B} {arr}
    (h : IsLax F.h G.h p.h q.h arr) {x y : T.Obj}
    (n : Free E (F.ob (p.ob x)) (G.ob (q.ob y))) (f : x ⟶ y)
    (a : p.h.map f = 0) (b : q.h.map f = 0) : f = 0 := by
  refine h.kernel_zero F.exact G.exact p.exact q.exact (T.triCat.shift_neg_one y) ?_ f a b
  obtain ⟨e⟩ := TriCat.Exact.shift (C := T.triCat) (D := E.triCat) (F := (G.comp q).h)
    (G.comp q).exact y (-1)
  exact fun z => ⟨0,0,(cancel_mono e.hom).mp ((n _).trans (n _).symm)⟩

end

variable {D E : DGCat.{0}} [Stable D] [Stable E] {p : Enh D E} {H : Lax p E.eta}


private lemma post_kill {K : Shape} {X Y : Diag K H.cat}
    (n : Free (K ⤇ E) (p.comp (H.p.comp X)) (H.q.comp Y))
    (h : X ⟶ Y) (l : (H.p.post K).h.map h = 0) (r : (H.q.post K).h.map h = 0) : h = 0 := by
  refine kill (H.post K) ?_ h l r
  change Free _ _ (E.eta.comp (H.q.comp Y))
  rw [DGCat.Obj.eta_comp]
  exact n

lemma Face.ext {K : Shape} {X Y : Diag K H.cat} {F F' : Diag K D} {G G' : Diag K E}
    {h k : X ⟶ Y} {f : F ⟶ F'} {g : G ⟶ G'} {a a' b b'}
    (x : Face H a a' b b' h f g) (y : Face H a a' b b' k f g)
    (n : (K ⤇ E).NoNeg (p.comp F) G') : h = k := by
  refine sub_eq_zero.mp (post_kill (free_neg (n.of_iso
    ((x.left.left.post p).iso).symm x.right.right.iso.symm)) _ ?_ ?_)
  · rw [Functor.map_sub]
    exact sub_eq_zero.mpr (x.left.symm.unique y.left.symm)
  · rw [Functor.map_sub]
    exact sub_eq_zero.mpr (x.right.symm.unique y.right.symm)

private lemma up {X : Diag seq H.cat}
    (l : seq.IsNull (H.p.comp X)) (e : seq.IsNull (p.comp (H.p.comp X)))
    (r : seq.IsNull (H.q.comp X)) : seq.IsNull X := by
  intro Y y h
  refine post_kill ?_ h (l _ (y.comp H.p) _) (r _ (y.comp H.q) _)
  exact e _ ((seq.stable_isConst.susp (TriCat.shift_neg_one ..)).mp (y.comp H.q))


private lemma down {Y : Diag twr H.cat}
    (l : twr.IsNull (H.p.comp Y)) (r : twr.IsNull (H.q.comp Y)) : twr.IsNull Y := by
  intro X x h
  refine post_kill ?_ h (l _ (x.comp H.p) _) (r _ (x.comp H.q) _)
  exact (twr.stable_isNull.susp (TriCat.shift_neg_one ..)).mp r _ ((x.comp H.p).comp p)

variable {B : SealBase} {s : Seal B} {m : Mode}

private lemma sound {X : Enh s.S H.cat}
    (l : s.Echo m (H.p.comp X)) (e : s.Echo m (p.comp (H.p.comp X))) (r : s.Echo m (H.q.comp X)) :
    s.Echo m X where
  up a i x h t := up
    (by rw [← DGCat.Obj.comp_assoc]; exact l.up a i x h t)
    (by rw [← H.p.comp_assoc X x, ← p.comp_assoc]; exact e.up a i x h t)
    (by rw [← DGCat.Obj.comp_assoc]; exact r.up a i x h t)
  down a i x h t := down
    (by rw [← DGCat.Obj.comp_assoc]; exact l.down a i x h t)
    (by rw [← DGCat.Obj.comp_assoc]; exact r.down a i x h t)


private lemma shift_echo {F G : Enh s.S D} (e : F ≅ G) (h : s.Echo m G) : s.Echo m F := by
  have t := (s.S ⇉ D).triCat.shift_one G
  exact ((s.stable_echo m).susp (t.of_iso e.symm (Iso.refl _))).mp
    (((s.stable_echo m).susp t).mpr h)

lemma Frame.echo {X : Enh s.S H.cat} {F : Enh s.S D} {G : Enh s.S E} {v : p.comp F ⟶ G}
    {a b} (x : Frame H X a b v)
    (l : s.Echo m F) (e : s.Echo m (p.comp F)) (r : s.Echo m G) : s.Echo m X :=
  sound (shift_echo x.left.iso l) (shift_echo (x.left.post p).iso e) (shift_echo x.right.iso r)

private lemma core {x y : H.cat.Obj} {f g : D.Obj} {q r : E.Obj}
    (n : E.NoNeg (p.ob f) r)
    (faith : Function.Injective (fun z : f ⟶ g => p.h.map z))
    (zero : ∀ z : q ⟶ r, z = 0)
    (i : H.p.ob x ≅ f) (j : H.p.ob y ≅ g)
    (c : H.q.ob x ≅ q) (d : H.q.ob y ≅ r)
    (iso : IsIso (H.glue y))
    (h : x ⟶ y) : h = 0 := by
  have z : H.q.h.map h = 0 := by
    rw [← cancel_mono d.hom, ← cancel_epi c.inv]
    exact (zero _).trans (zero _).symm
  refine kill H.root (free_neg (n.of_iso (p.h.mapIso i).symm d.symm)) h ?_ z

  have k : p.h.map (H.p.h.map h) = 0 := by
    rw [← cancel_mono (H.glue y), ← H.root.natural, z, Functor.map_zero, comp_zero, zero_comp]
  rw [← cancel_mono j.hom, ← cancel_epi i.inv]
  apply faith
  simp only [Functor.map_comp,k,Functor.map_zero]

variable {X Y : Enh s.S H.cat} {F G : Enh s.S D} {v : p.comp F ⟶ p.comp G}

lemma Relative.frame_orth {a a' b b'} (r : s.Relative m p F G)
    (x : Frame H X a b v) (y : Frame H Y a' b' (𝟙 (p.comp G))) : s.Orth X Y := by
  intro i t h k high low
  obtain ⟨n,faith⟩ := r.cut i high low
  refine core (r := (p.comp G).ob k) (q := (p.comp G).ob h)
    n faith (r.orth i high low)
    (x.left.vertex h).iso (y.left.vertex k).iso
    (x.right.vertex h).iso (y.right.vertex k).iso ?_
  have u := y.square.vertex k
  rw [H.vertex,atV_id] at u
  have z := u.comm
  rw [Category.comp_id, ← Iso.eq_comp_inv] at z
  rw [z]
  infer_instance


omit [Stable D] [Stable E] in
private lemma first {G : Enh s.S E}
    (e : p.comp (F.comp s.gen) = G.comp s.gen) :
    Aligned (𝟙 (p.comp (F.comp s.gen))) (preMap s.gen (𝟙 G)) := by
  rw [preMap_id]
  exact .id e

lemma Relative.square [LaxLaw] (r : s.Relative m p F G)
    (sp : s.Spec m) : s.Pulls p F G := by
  obtain ⟨J⟩ := LaxLaw.lax p E.eta
  intro u v e
  obtain ⟨X,a,b,x⟩ := exists_frame J v
  obtain ⟨Y,c,d,y⟩ := exists_frame J (𝟙 (p.comp G))
  have bij : Function.Bijective (fun h : X ⟶ Y => preMap s.gen h) :=
    sp.bijective (x.echo r.echoF r.echoPF r.echoPG)
      (y.echo r.echoG r.echoPG r.echoPG) (r.frame_orth x y)
  have E0 := p.comp_assoc G s.gen
  have j := first E0.symm
  have xs := x.pre s.gen E0 e.symm
  have ys := y.pre s.gen E0 j.symm
  obtain ⟨t,w⟩ := xs.full ys (f := u) (g := 𝟙 _) rfl
  obtain ⟨h,rfl⟩ := bij.2 t
  obtain ⟨f,g,z⟩ := x.face y h
  have i : g = 𝟙 _ :=
    (sp.bijective r.echoPG r.echoPG r.orth).1
      ((z.pre s.gen).right.unique (w.right.adapt .refl j))
  subst g
  refine ⟨f,⟨(z.pre s.gen).left.unique w.left, ?_⟩, ?_⟩

  · simpa only [Category.comp_id] using (z.comm x y).symm
  rintro f' ⟨uf,vf⟩
  obtain ⟨k,q⟩ := x.full y (f := f') (g := 𝟙 _) (by rw [Category.comp_id, Category.comp_id,vf])
  suffices k = h by
    subst k
    exact q.left.unique z.left
  apply bij.1
  have qs := q.pre s.gen
  rw [uf] at qs
  have n := r.seed
  rw [p.comp_assoc F s.gen] at n
  exact qs.ext ⟨w.left, w.right.adapt .refl j⟩ n

theorem relative_proof [LaxLaw] : RelativeLaw where
  pulls sp r := r.square sp

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
