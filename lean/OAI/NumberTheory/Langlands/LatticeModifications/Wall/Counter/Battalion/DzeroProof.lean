module

import OAI.NumberTheory.Langlands.AG.Tangent.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Append
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.SoundDzero

/-! # Measured identities transfer to the eventual desk -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

variable {B : Battalion S σ} {i j k : B.I} [B.Rich] [Finite σ]

open GD Tangent

section

variable (i) (s : (B.q i).Pixel)

def quoteRun : Chars (measured i s) →ₐ[ℝ] Run i s.set :=
  SymmetricAlgebra.lift ((price i s).comp (measured i s).subtype)

lemma quoteRun_ι (x) :
    quoteRun i s (SymmetricAlgebra.ι ℝ (measured i s) x) = price i s x :=
  SymmetricAlgebra.lift_ι_apply _ _

end

variable {s : (B.q i).Pixel}

def Move.test (f : B.Move i j) {t} (h : t ≤ f.pixel s) :
    Test (measured i s) (measured j t) :=
  ⟨_,f.toGD h,fun _ => f.measures h⟩

lemma Move.read_quote (f : B.Move i j) {t} (h : t ≤ f.pixel s) (x) :
    f.read h (quoteRun i s x) = quoteRun j t ((f.test h).pull x) := by
  suffices ((f.read h).restrictScalars ℝ).comp (quoteRun i s) =
    (quoteRun j t).comp (f.test h).pull from DFunLike.congr_fun this _
  ext y
  change f.read h (quoteRun i s _) = quoteRun j t ((f.test h).pull _)
  rw [Test.pull_ι, quoteRun_ι, quoteRun_ι]
  exact f.read_price h y.2

section
variable {k' : Type} [Field k'] {X : Space k'} {G : GD X} {M : EQC G}
  (d : M ⟶ EQC.unit G)

private lemma image_bot (h : QC.imageIdeal d.hom = ⊥) : d.hom = 0 :=
  QC.hom_ext (fun _ x m => (QC.imageIdeal_le ..).mp h.le x m)


private lemma image_good : (QC.imageIdeal d.hom).good ⊆ QC.surjLocus d.hom := by
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    rw [QC.surjLocus_field,QIdeal.mem_good]
    intro h
    have t : (QC.imageIdeal d.hom).val x = ⊤ :=
      (eq_bot_or_eq_top ((QC.imageIdeal d.hom).val x : Ideal K)).resolve_left (fun e => h e.le)
    intro y
    change y ∈ (QC.imageIdeal d.hom).val x
    rw [t]
    trivial

private lemma image_principal [StampAPI]
    (w : EStamp G) (a : w.stamp.Air G)
    (i : QC.imageIdeal d.hom = w.stamp.ideal)
    {N : Span G} (m : wt w.L ∈ N) : Principal N d := by
  refine .inr ⟨?_,w.L,EStamp.div a d i.le,w.e,m,
    a.regular.surjective_div d.hom i,(EStamp.div_e ..).symm⟩
  apply Dense.mono (image_good d)
  rw [i]
  exact a.dense
end

variable [ChartedAPI R.k] [FloorAPI R.k] [StampAPI]

lemma by_principal {M : EQC s.gd} (d : M ⟶ EQC.unit s.gd)
    (m : M.val.IsFinite) (x : Run i s.set)
    (z : ∀ j (f : B.Move i j) (t) (h : t ≤ f.pixel s),
      Principal (measured j t) ((EQC.pull (f.test h).g).map d) → f.read h x = 0) :
    x = 0 := by
  apply zero_of_later
  refine (split_ideal (s:=s) _ (GD.keeps_image d) (QC.imageIdeal_fg _ m)).mono ?_
  rintro j f ⟨r,t,h,k,c,e,u,a⟩
  refine f.read_cover c (z _ _ _ _ ?_) (z _ _ _ _ ?_)
  · exact image_principal ((EQC.pull (f.test h).g).map d) _ a u ⟨_, receipt_value (s:=t) r⟩
  · exact .inl (image_bot _ e)


lemma quote_zero {X : Space R.k} {G : GD X} {N : Span G} {x} (d : Dzero N x)
    (q : Test N (measured i s)) : quoteRun i s (q.pull x) = 0 := by
  induction d generalizing i with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,ih,jh,add_zero]
  | mul_left _ _ ih => rw [map_mul,map_mul,ih,mul_zero]
  | empty h =>
    exact Run_empty (Set.eq_empty_of_forall_notMem fun _ hp => by
      obtain ⟨p,_⟩ := s.range.symm.subset hp
      exact h.false (ptMap q.f p)) _
  | append L m d _ ih =>
    rw [map_mul,map_mul,q.pull_charLine,charLine,quoteRun_ι]
    refine append ⟨L.pull q.g,(EQC.pull q.g).map d⟩ (q.measured m) _ ?_
    intro j f t h e
    rw [f.read_quote, ← Test.pull_comp, ← Test.pull_identity ((q.comp _).pull _)]
    exact ih (q.comp (f.test h)) t.reduced (image_bot _ e) (Test.identity _)
  | principal m d _ ih =>
    refine by_principal ((EQC.pull q.g).map d) (m.pull q.f).isFinite _ ?_
    intro j f t h e
    rw [f.read_quote, ← Test.pull_comp, ← Test.pull_identity ((q.comp _).pull _)]
    exact ih (q.comp (f.test h)) t.reduced e (Test.identity _)


lemma soundDzero (B : Battalion S σ) [B.Rich] : B.SoundDzero := by
  intro i x h
  suffices Fades i Set.univ ((B.q i).sign x) from this.top.some
  let s : (B.q i).Pixel := ⊤
  let q : Test (B.q i).Measured (measured i s) :=
    ⟨_, s.map, fun _ ⟨v,e⟩ => e ▸ ⟨v,rfl⟩⟩
  have r : (quoteRun i s).comp (q.pull.comp (B.q i).color) =
      ((run i s.set).restrictScalars ℝ).comp (B.q i).sign := by
    ext v
    change quoteRun i s (q.pull ((B.q i).color ((B.q i).mark v))) =
      run i s.set ((B.q i).sign ((B.q i).mark v))
    rw [color_mark,sign_mark,Test.pull_ι,quoteRun_ι]
    exact price_value i s v
  exact run_zero.mp ((DFunLike.congr_fun r.symm x).trans (quote_zero h q))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
