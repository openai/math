module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hum
public import OAI.NumberTheory.RankCircuits.XL.Seed.Tuned

import OAI.NumberTheory.RankCircuits.XL.Seed.Bore
import OAI.NumberTheory.RankCircuits.XL.Seed.Scarf
import OAI.NumberTheory.RankCircuits.XL.Seed.Gale
import OAI.NumberTheory.RankCircuits.XL.Seed.Dress

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField North Filter

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

def glyph : Scoreline := fun g ↦
  ∑ a : Emb K, if g ∈ a.den then glow (χ.val a g) else 0

lemma glyph_one : χ.glyph 1 = deg K := by
  simp [glyph, one,Emb.card,deg]

def Blank := ∀ a g, g ∈ a.den → χ.val a g = 0

private def Fits (H : Hecke K) (p : Nat.Primes) : Prop :=
  Glassy K p ∧ (∀ v ∈ above K p, v ∉ H.F.bad) ∧
  ∀ v ∈ above K p, H.χ v.atom = χ.ping v

private lemma fits_zero (b : χ.Blank) :
    ∀ᶠ p in cofinite, χ.Fits 0 p := by
  filter_upwards [glassy K] with p g
  refine ⟨g,by simp, fun v m ↦ ?_⟩
  obtain ⟨a,rfl⟩ := send (mem_above.mp m)
  rw [χ.ping_eq g a rfl,b _ _ (g.fixes a)]; rfl

private lemma find_fitting [IsTotallyComplex K] :
    ∃ H, (χ.Blank → H = 0) ∧ ∀ᶠ p in cofinite, χ.Fits H p := by
  by_cases b : χ.Blank
  · exact ⟨0,fun _ ↦ rfl,χ.fits_zero b⟩
  obtain ⟨S,h⟩ := off_finset χ.usual
  have := fillElls
  obtain ⟨n,r⟩ := (Ells.law (Finset.insert_nonempty trio S)
    (χ := χ) (fun p m ↦ h p (fun hp ↦ m (Finset.mem_insert_of_mem hp)))).smooth
  let t := over K (insert trio S)
  have sm : Smooth t χ.tint := ⟨n,fun x c ↦ congrArg Subtype.val (r x c)⟩
  obtain ⟨F,sub,_,pr,e⟩ := sm.primary
  refine ⟨⟨_,_,pr⟩,fun k ↦ False.elim (b k),?_⟩
  filter_upwards [glassy K,V.above_cofinite (show ∀ᶠ v in cofinite, v ∉ t from
    t.finite_toSet.compl_mem_cofinite)] with p glass away
  simp_rw [← mem_above] at away
  exact ⟨glass,fun v m f ↦ away v m (sub f),
    fun v m ↦ (e _ (Away.atom (away v m))).trans (χ.atom v)⟩

omit [NumberField K] in
private lemma powers {a : Emb K} {g} (m : g ∈ a.den) (n : ℕ) :
    glow (χ.val a (g^n)) = glow (χ.val a g)^n := by
  induction n with
  | zero => simp [one]
  | succ n ih => rw [pow_succ,χ.mul (pow_mem m _) m,glow_add,ih,pow_succ]

variable {p : Nat.Primes}

private lemma reads {H : Hecke K} (fit : χ.Fits H p) (k : ℕ+) :
    H.echo (p,k) = χ.glyph (fr p ^ k.val) := by
  obtain ⟨g,off,h⟩ := fit
  let l (v : V K) := if v.f ∣ k.val then glow (χ.ping v) ^ (k.val / v.f) else 0
  change Paint.echo H.F.bad H.χ (p,k) = _
  rw [Paint.echo_apply,glyph]
  trans ∑ a, l (post p a)
  · rw [sum_post]
    apply Finset.sum_congr rfl
    intro v m
    rw [Paint.leaf_apply,Paint.val_atom,ite_eq_right (off v m),g.e v (mem_above.mp m),h v m]
    simp [l,mem_above.mp m]
  · apply Finset.sum_congr rfl
    intro a _
    dsimp only [l]
    refine if_ctx_congr (g.period a k.val).symm (fun fix ↦ ?_) (fun _ ↦ rfl)
    rw [χ.ping_eq g a rfl,← χ.powers (g.fixes a),← pow_mul,
      Nat.mul_div_cancel' ((g.period ..).mp fix)]

variable {G : Type} [Group G] (π : GQ →* G)

def Naps : Prop := ∀ g, π g = 1 → ∀ a, g ∈ χ.hush a

private lemma dry {H : Hecke K} (nap : χ.Naps π) (sun : sunny π p)
    (fit : χ.Fits H p) (away : Away (above K p) H.pad) :
    H.Dry p := by
  have hh := nap (fr p) sun
  obtain ⟨g,off,e⟩ := fit
  refine ⟨⟨fun a ↦ g.e _ (post_p ..),?_⟩,Finset.disjoint_right.mpr (fun v ↦ off v),away,?_⟩
  · intro a b eq
    obtain ⟨z,h⟩ := (g.fiber a b).mp eq
    exact (show fr p ^ z • a = a from a.den.zpow_mem (hh a).1 z).symm.trans h
  apply D.span_ind (motive := fun J ↦ H.χ J = 0) _ (by simp)
    (fun _ _ x y ↦ by rw [map_add,x,y,add_zero])
    (fun _ x ↦ by rw [map_neg,x,neg_zero])
  intro v m
  have mv : v ∈ above K p := by
    rw [← p_bad]
    exact of_not_not (fun n ↦ Finsupp.mem_support_iff.mp m (D.zero_off (p_nn p) n))
  obtain ⟨a,rfl⟩ := send (mem_above.mp mv)
  rw [e _ mv,χ.ping_eq g a rfl]
  exact ((χ.hush a).pow_mem (hh a) _).2

lemma certified [IsTotallyComplex K] (nap : χ.Naps π)
    {c : Census} (b : ∀ p r, c p r → χ.Blank ∧ mugshot π p r) :
    Certified (sunny π) c χ.glyph := by
  obtain ⟨H,z,fits⟩ := χ.find_fitting
  have e : deg K = 2 * slots K := by rw [Nat.mul_comm,slots_double]
  refine ⟨H.cond,⟨_,_,_,H.organic,fits.mono (fun _ f ↦ χ.reads f),
    by rw [χ.glyph_one,e]; simp,H.mirror,?_⟩,?_⟩
  · have aw : ∀ᶠ p in cofinite, Away (above K p) H.pad := by
      simp only [Away,mem_above]
      exact V.above_cofinite ((show ∀ᶠ v in cofinite, v ∉ H.pad.support from
        H.pad.support.finite_toSet.compl_mem_cofinite).mono (by simp))
    filter_upwards [fits,aw] with p f a sun ν ne
    have d := χ.dry π nap sun f a
    have m := (d.jacket ν ne).mirror
    rw [d.jacket_echo,d.jacket_cond,d.jacket_root _ _ _ e,e,pow_mul] at m
    simpa only [zpow_natCast] using m
  · intro p r u
    obtain ⟨blank,k⟩ := b p r u
    have per : χ.glyph = pass K := by
      funext g
      exact Finset.sum_congr rfl fun a _ ↦ if_ctx_congr
        (show g ∈ a.den ↔ g • a = a from Iff.rfl)
        (fun h ↦ by rw [blank _ _ h,glow_zero]) (fun _ ↦ rfl)
    rw [per,z blank,Hecke.cond,Hecke.F_zero,D.norm_zero,mul_one]
    exact bill_pass p (fun g h a ↦ (nap g h a).1) k
