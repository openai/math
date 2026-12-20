module

public import OAI.NumberTheory.Transcendence.Deep.LDR.EtaleDimension
public import OAI.NumberTheory.Transcendence.Deep.CD.Supports
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# p-local cohomological dimension and final bounds

On proper schemes over a strictly Henselian base in mixed characteristic,
the mod p bound follows by proper base change. Thus with p-local
coefficients the cohomology is rational from some degree on, and vanishes
there by the rational bound (and commutation of rationalization with
cohomology).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.CD
open Function
open Site (G)

universe u
variable {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]

lemma colim_point {M : I → Type u} [∀ i, AddCommGroup (M i)]
    (s : ∀ ⦃i j⦄, i ≤ j → M i →+ M j)
    (sr : ∀ i x, s (le_refl i) x = x)
    (st : ∀ {i j k} (e : i ≤ j) (d : j ≤ k) x, s (e.trans d) x = s d (s e x)) :
    ∃ (N : AddCommGrpCat.{u}) (g : ∀ i, M i →+ N), IsDirectLimit.Add s g := by
  have : DirectedSystem M (fun _ _ e => ⇑(s e)) :=
    ⟨sr, fun _ _ _ e d x => (st e d x).symm⟩
  refine ⟨AddCommGrpCat.of (DirectLimit M @s), fun i =>
    { toFun := fun x => ⟦⟨i,x⟩⟧
      map_zero' := (DirectLimit.zero_def i).symm
      map_add' := fun x y => (DirectLimit.add_def i x y).symm },
    ⟨sr, st, ?_, ?_, ?_⟩⟩
  · intro i j e x
    exact Quotient.sound ⟨j, le_rfl, e, sr ..⟩
  · rintro ⟨i,x⟩
    exact ⟨i,x,rfl⟩
  · intro i x y h
    obtain ⟨k,e,_,eq⟩ := Quotient.exact h
    exact ⟨k,e,eq⟩

public lemma colim_exists {S : Site} {A : I → AbSh.{_,u} S}
    (s : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j))
    (sr : ∀ i q x, (s (le_refl i)).app q x = x)
    (st : ∀ {i j k} (e : i ≤ j) (d : j ≤ k) q x,
      (s (e.trans d)).app q x = (s d).app q ((s e).app q x)) :
    ∃ (B : AbSh.{_,u} S) (g : ∀ i, (A i).Hom B),
      ∀ q, IsDirectLimit.Add (fun _ _ e => (s e).app q) (fun i => (g i).app q) := by
  choose N g hg using fun q => colim_point (fun _ _ e => (s e).app q)
    (fun i => sr i q) (fun e d => st e d q)
  let t q i := (G.mapAddHom (fun r => g r i)).comp ((A i).sheets.coactAddHom q)
  have step q {i j} (e : i ≤ j) x : t q j ((s e).app q x) = t q i x := by
    change G.map _ ((A j).sheets.coact q _) = G.map _ ((A i).sheets.coact q _)
    rw [(s e).map.coact, G.map_map]
    exact congrArg (fun u => G.map u _) (funext fun r => funext ((hg r).comm e))
  let a q := (hg q).descAdd (t q) (step q)
  have e q i x : a q (g q i x) =
      G.map (fun r => g r i) ((A i).sheets.coact q x) :=
    (hg q).descAdd_ι (t q) (step q) i x
  have co : G.IsCoaction (fun q => a q) := by
    constructor
    · intro q y
      obtain ⟨i,x,rfl⟩ := (hg q).surj y
      rw [e,G.extract_map,Sheets.extract_coact]
    · intro q y
      obtain ⟨i,x,rfl⟩ := (hg q).surj y
      rw [e,G.dup_map,Sheets.dup_coact,G.map_map,G.map_map]
      exact congrArg (fun u => G.map u _) (funext fun r => funext (e r i)).symm
  let b := Sheets.ofCoalgebra _ co
  have eb : b.coact = (fun q => ⇑(a q)) := Sheets.coact_ofCoalgebra _ _
  have hb := b.additive_of_coact_add (fun q x y => by rw [eb]; exact map_add (a q) x y)
  exact ⟨⟨N,b,hb⟩, fun i => ⟨fun q => g q i,
    ((A i).sheets.map_iff_coact b _).mpr (by rw [eb]; exact fun q => e q i)⟩, hg⟩

section
variable {S : Site.{u}} (p : ℕ) {c : ℕ}
universe w
variable (A : AbSh.{u,w} S)

def times (p : ℕ) : A.Hom A := p • AbSh.Hom.id A

lemma times_app (p : ℕ) (q) (x) : (times A p).app q x = p • x := by
  rw [times, AbSh.Hom.nsmul_app, Pi.smul_apply, AddMonoidHom.smul_apply]
  rfl

lemma inj_times
    (hm : ∀ B : AbSh.{u,w} S, (∀ q (x : B.stalk q), p • x = 0) →
      ∀ i : ℤ, c < i → Subsingleton (B.H i))
    (i : ℤ) (hi : c + (1 : ℤ) < i) :
    Injective ((times A p).H i) := by
  let f := times A p
  have h1 := f.toRange.shortExact_kernelι f.toRange_surjective
  have v1 : Subsingleton (f.toRange.kernel.H i) := hm _ (fun q x => by
    refine Subtype.ext ((times_app A p q x.val).symm.trans ?_)
    have e : f.toRange.app q x.val = 0 := x.property
    exact congrArg Subtype.val e) _ (by omega)
  have h2 : AbSh.ShortExact f.rangeι f.cokernelπ :=
    ⟨f.rangeι_injective, A.mkQ_exact _ _, f.cokernelπ_surjective⟩
  have v2 : Subsingleton (f.cokernel.H (i-1)) := hm _ (fun q y => by
    obtain ⟨x,rfl⟩ := f.cokernelπ_surjective q y
    rw [← map_nsmul]
    exact (f.cokernelπ_exact q _).mpr ⟨x,times_app ..⟩) _ (by omega)
  change Injective (f.H i)
  rw [← f.rangeι_toRange, AbSh.Hom.comp_H]
  exact (Cx.inj_of_exact_zero (h2.les.left (sub_add_cancel i _)) v2).comp
    (Cx.inj_of_exact_zero (h1.les.mid i) v1)

lemma inj_pow {i : ℤ} (h : Injective ((times A p).H i)) (n : ℕ) :
    Injective ((times A (p ^ n)).H i) := by
  induction n with
  | zero =>
    rw [pow_zero,times,one_smul,AbSh.Hom.id_H]
    exact injective_id
  | succ n ih =>
    have e : times A (p ^ (n+1)) = (times A (p ^ n)).comp (times A p) := by
      refine AbSh.Hom.ext (funext fun q => AddMonoidHom.ext fun x => ?_)
      change (times A _).app q _ = (times A _).app q ((times A p).app q x)
      rw [times_app, times_app, times_app, pow_succ, mul_smul]
    rw [e, AbSh.Hom.comp_H]
    exact ih.comp h

lemma localize (hp : 1 < p)
    (hc : CohCompactSite.{u,0,w} S) (hr : S.CD.{u,w} (· ≠ 0) c)
    (hm : ∀ B : AbSh.{u,w} S, (∀ q (x : B.stalk q), p • x = 0) →
      ∀ i : ℤ, c < i → Subsingleton (B.H i)) :
    S.CD.{u,w} (fun n => ¬ p ∣ n) (c+1) := by
  intro A h i hi
  let s {m n : ℕ} (_ : m ≤ n) := times A (p ^ (n-m))
  obtain ⟨B,g,t⟩ := colim_exists (A := fun _ : ℕ => A) @s
    (fun m q x => by simp [s, times_app]) (fun {k m n} e d q x => by
      unfold s
      rw [times_app, times_app, times_app, show n-k = (n-m)+(m-k) by omega, pow_add, mul_smul])
  have incr q n x : p • (g (n+1)).app q x = (g n).app q x := by
    simpa only [s, times_app, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one, map_nsmul] using
      (t q).comm (Nat.le_succ n) x
  have invp q : Bijective (p • · : B.stalk q → B.stalk q) := by
    constructor
    · intro x y e
      obtain ⟨n,x,y,rfl,rfl⟩ := (t q).surj₂ x y
      obtain ⟨k,d,w⟩ := (t q).eq ((map_nsmul _ p x).trans (e.trans (map_nsmul _ p y).symm))
      dsimp only at w
      rw [map_nsmul, map_nsmul] at w
      rw [← (t q).comm d x, ← (t q).comm d y, ← incr, ← incr q k ((s d).app q y),
        ← map_nsmul, ← map_nsmul ((g (k+1)).app q)]
      exact congrArg _ w
    · intro x
      obtain ⟨n,x,rfl⟩ := (t q).surj x
      exact ⟨_,incr q n x⟩
  have hb : B.Inverts (· ≠ 0) := by
    intro q n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases a : p ∣ n
      · obtain ⟨m,rfl⟩ := a
        have hm : m ≠ 0 := fun h => hn (by rw [h,mul_zero])
        have hm' : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_ne_zero hm)
        simp only [mul_smul]
        exact (invp q).comp (ih m hm' hm)
      · constructor
        · intro x y e
          obtain ⟨m,x,y,rfl,rfl⟩ := (t q).surj₂ x y
          obtain ⟨k,d,w⟩ := (t q).eq ((map_nsmul _ n x).trans (e.trans (map_nsmul _ n y).symm))
          dsimp only at w
          rw [map_nsmul, map_nsmul] at w
          rw [← (t q).comm d x, ← (t q).comm d y]
          exact congrArg _ ((h q n a).1 w)
        · intro x
          obtain ⟨m,x,rfl⟩ := (t q).surj x
          obtain ⟨y,rfl⟩ := (h q n a).2 x
          exact ⟨_, (map_nsmul _ n y).symm⟩
  have := hr B hb i (by omega)
  constructor
  intro x y
  obtain ⟨n,e,w⟩ := (continuous hc (A := fun _ : ℕ => A) @s g t i).eq
    (i := 0) (x := x) (y := y) (Subsingleton.elim ..)
  exact inj_pow p A (inj_times p A hm i (by omega)) (n-0) w

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open IsLocalRing

variable [SiteTower.Continuity.{1,1,0,1,1}] [EtLocalBC.{1}] [EtIntegralBC.{1}]
  {X : Scheme.{0}} [NoetherianSpace X]

lemma rational {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    (EtSite X).CD.{1,1} (· ≠ 0) (2*d+1) := by
  intro A h i hi
  exact dimension (p := 0) (fun ne => (ne rfl).elim) hd
    (fun q => ⟨zero_smul _,fun _ => h q⟩) (by simpa using hi)

variable [EtProperBaseChange.{1}]

lemma mixed {R : Type} [CommRing R] [StrictHenselian R] (f : X ⟶ Sp R) [IsProper f]
    {p : ℕ} (hp : p.Prime) [CharP (ResidueField R) p]
    {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    (EtSite X).CD.{1,1} (fun n => ¬ p ∣ n) (2*d+1+1) := by
  refine localize p hp.one_lt (EtSite.cohCompactSite X) (rational hd) ?_
  intro A h i hi
  let b := Sp.map (residue R)
  have : IsClosedImmersion b := .spec_of_surjective _ residue_surjective
  let j := pullback.fst f b
  have e := j.isClosedEmbedding.isInducing
  have := e.noetherianSpace
  have hb : Base p (Sp (ResidueField R)) :=
    fun _ => ⟨hp, fun K _ g => CharP.of_ringHom_of_ne_zero (Sp.pre g) p hp.ne_zero⟩
  have : Subsingleton (((EtSite.map j).pullAb A).H i) :=
    dimension (hb.pull (pullback.snd f b)) (e.topologicalKrullDim_le.trans hd)
      (fun q => ⟨h _,fun z => (hp.ne_zero z).elim⟩) (by simpa using hi)
  have t : (A.single 0).KilledBy p :=
    CxSh.killedBy_iff.mpr fun q => Cx.killedBy_iff.mpr fun _ x => Cx.single.ext (h q x.val)
  have inj := (((EtProperBaseChange.compare (.of_hasPullback f b)
    (isStrictCenter_closedPoint _) (isStrictCenter_closedPoint _) (comap_closedPoint (residue R))
    ⟨_,AbSh.single.isGE A 0⟩ (t.isTorsion hp.pos)).arrow
      (sing _ A) rfl (pull_sing _ _) i).1)
  exact ⟨fun x y => inj (@Subsingleton.elim _ this _ _)⟩

open Arith.Local

public theorem of_hypotheses : LDR.EtCD where
  arithmetic p _ d := by
    have : StrictHenselian (integers (Qpbar p)) :=
      ⟨inferInstanceAs (IsSepClosed (res (Qpbar p)))⟩
    have : CharP (ResidueField (integers (Qpbar p))) p :=
      inferInstanceAs (CharP (res (Qpbar p)) p)
    exact ⟨_, fun _ f _ _ hd => mixed f Fact.out hd⟩
  generic p _ d := ⟨_, fun _ _ _ _ hd => rational hd⟩

end OAI.NumberTheory.Transcendence.Deep.CD
