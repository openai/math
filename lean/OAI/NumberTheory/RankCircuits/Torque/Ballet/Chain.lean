/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Session

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


lemma Jog.chain {n} (U : Fin (n+1) → V.Flag) {b}
    (h : ∀ i : Fin n, Jog (U i.succ) (U i.castSucc) b) :
    Jog (U (Fin.last n)) (U 0) (n*b) := by
  suffices ∀ i, Jog (U i) (U 0) ((i.val:ℝ)*b) from this _
  intro i; induction i using Fin.induction with
  | zero => simpa using Jog.refl (U 0)
  | succ i ih => exact ((h i).trans ih).mono (by simp; linarith)

lemma telescope {n} (U : Fin (n+1) → G.R) (F : Fin n → G.R) {c}
    (h : ∀ i : Fin n, Capped (F i + (U i.succ - U i.castSucc)) c) :
    Capped ((U (Fin.last n) - U 0) + ∑ i, F i) (n*c) := by
  have s := Capped.sum Finset.univ (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  refine s.down (AlmostLE.of_le ?_)
  linear_combination (Fin.sum_univ_succ U) - (Fin.sum_univ_castSucc U)

lemma Span.tiny {X Y : V.Flag} (h : Span X Y 0) : X.nd Y ≺ 1 := by
  trop only [h, EmbedStd.zero (K:=G.R)]


private lemma choose_chain {n} (M : Fin (n+1) → Type*) (x : M 0)
    (R : ∀ i : Fin n, M i.castSucc → M i.succ → Prop)
    (h : ∀ i u, ∃ v, R i u v) :
    ∃ f : ∀ i, M i, f 0 = x ∧ ∀ i, R i (f _) (f _) := by
  choose g hg using h
  refine ⟨Fin.induction x g, Fin.induction_zero .., fun i => ?_⟩
  beta_reduce
  rw [Fin.induction_succ]
  exact hg ..

theorem Laws.perform [C.Compact] [w.Graded]
    (h : Laws p a m K z) {S} (run : p.Run K S) :
    p.Perform a m (factor m K) := by
  intro F fits close

  let M (i : Fin (d.N+1)) :=
    {U : V.Flag // U.Fits t.h ∧ Span U (p.store S i.val) 0}
  let start : M 0 :=
    ⟨F none, fits none, (Span.of_tiny (close none)).touch ((run.zero.move _).symm)⟩

  let main (r : d.Run) (X : V.Flag) :=
    cost a ε m X (p.ante (some r)) - cost a ε m (F (some r)) (p.ante (some r))
  let mem (i) (u : M i) := cost a ε m u.val (p.compare i.val)
  let R (r : Fin d.N) (u : M r.castSucc) (v : M r.succ) :=
    Jog v.val u.val (radius d q q.C) ∧
    ∃ X, Jog X (F (some r)) (radius d q q.C) ∧ Span X (p.goal r) 0 ∧
      Capped (main r X + (mem _ v - mem _ u)) (bill d q m K)


  have step (r u) : ∃ v, R r u v := by
    let s : Session p a m K z S r :=
      ⟨_,_,fits (some r),u.property.1,Span.of_tiny (close (some r)),u.property.2,h,run⟩
    obtain ⟨X,V,j,k,x,v,c⟩ := s.settle
    exact ⟨⟨_, k.fits u.property.1,v⟩, k, X,j,x,c⟩
  obtain ⟨u,e,path⟩ := choose_chain M start R step
  choose X move span cap using fun r => (path r).2

  refine ⟨fun r => r.elim (u (Fin.last d.N)).val X, ?_, fun j => (span j).tiny, ?_⟩
  · rintro (_|r)
    · have j := Jog.chain (fun i => (u i).val) (fun r => (path r).1)
      rw [e] at j
      exact (j.mono (mul_le_mul_of_nonneg_left (radius_final d q)
        (Nat.cast_nonneg _))).2
    · exact ((move r).mono (radius_final d q)).2
  · rw [Fintype.sum_option, ← h.fit.compare_final, ← h.fit.compare_zero]
    have tel := telescope (fun i => mem i (u i)) (fun i => main i (X i)) cap
    rw [e] at tel
    exact tel.mono (total_bill d q h.mp h.fit.one)


/-- It remains to construct price-free runs (tangent geometry and sticky analysis). -/
theorem of_run (have_run :
    ∀ {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
      {d : Recipe} {q : Strip} {ε : ℝˢ} {p : Play d q ε V} {z K},
      Fit p z K → ∃ S, p.Run K S) :
    Theorem := by
  intro m mp K kp
  refine ⟨factor m K, factor_one mp kp, ?_⟩
  intro G κC C κH H t w _ _ V V' d q ε p z a floor pack angle quota
  have h : Laws p a m K z :=
    ⟨⟨floor.small,floor.large,floor.wide,pack,angle,kp⟩,floor,mp,quota⟩
  obtain ⟨_,run⟩ := have_run h.fit
  exact h.perform run
