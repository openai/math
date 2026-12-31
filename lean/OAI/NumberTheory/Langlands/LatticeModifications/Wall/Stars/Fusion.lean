module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Allocation
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj

/-! # Star fusion -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars
open _root_.CategoryTheory AG Space Filter Mint MulOpposite Set

variable {R : Roster} {S : Shape R} {a r b : ℕ} {l H : Eon} {i : R.I}
  {lo : l.Valid S a} {hi : H.Valid S b} {T : Reed S} {A B : R.Alg}

variable {D : Setting R} {V : Subgroup R.JAll}

/-- Rational gauges moving at most n. -/
@[expose] public def sky (R : Roster) (n : ℕ) : Set R.JAll :=
  { j | ∀ i, (J.gauge (j i)).Bounded n }

/-- Picks enough cosets to cover sky n. We support larger finite portions. -/
@[expose] public def Covers (V : Subgroup R.JAll) (n : ℕ) (P : Finset R.JAll) : Prop :=
  (∀ j ∈ sky R n, ∃ k ∈ P, j⁻¹ * k ∈ V) ∧
  ∀ j ∈ P, ∀ k ∈ P, j⁻¹ * k ∈ V → j = k

public lemma exists_covers [R.Valid] (v : IsOpen (V : Set R.JAll)) (n : ℕ) :
    ∃ P, Covers V n P ∧ ∀ j ∈ P, j ∈ sky R n := by
  classical
  let f : R.JAll → R.JAll ⧸ V := QuotientGroup.mk
  have hs : IsCompact (sky R n) := isCompact_pi_infinite fun _ => J.compact_bounded ..
  let := QuotientGroup.discreteTopology v
  let I := f '' sky R n
  have : Finite I := (hs.image QuotientGroup.continuous_mk).finite_of_discrete
  choose g b e using fun x : I => x.property
  let := Fintype.ofFinite I
  refine ⟨Finset.univ.image g,⟨?_, ?_⟩, ?_⟩
  · exact fun j hj => ⟨_, Finset.mem_image_of_mem g (Finset.mem_univ _),
      QuotientGroup.eq.mp (e ⟨_, j,hj,rfl⟩).symm⟩

  · intro j hj k hk m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hk
    exact congrArg g (Subtype.ext ((e x).symm.trans ((QuotientGroup.eq.mpr m).trans (e y))))
  · intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    exact b x

/-- Reference marking stays in radius r. -/
@[expose] public def SmallPole (r : ℕ) (i : R.I) [PerfectRing A R.p] (x : Badge S A) :=
  (S.coreSub r i).mem (x.pole.1 i)

private lemma bounded_of_names [Subsingleton R.I] [PerfectRing A R.p]
    [Nontrivial A] (x : Badge S A) (hx : SmallPole r i x)
    {j : R.JAll} {z : lo.piece i A} (e : lo.Named i (j⁻¹ • x) z) :
    j ∈ sky R (a+r) := by
  intro i'
  obtain rfl := Subsingleton.elim i i'
  have h1 : SmallPole a i (j⁻¹ • x) := by
    rw [SmallPole, e.pole]; exact z.1.1.1.2.2
  have hh : Within (a+r) ((latSpace.translate (j i)).app (latSpace.std _ _ _ A))
      (latSpace.std _ _ _ _) := by
    have h1 : Within a ((j⁻¹ • x).pole.1 i).1.tgt (latSpace.std _ _ _ _) := h1
    have h2 := h1.map (latSpace.shrinkHom_translate (j i))
    have h3 : SmallPole r i (j • (j⁻¹ • x)) := by simpa using hx
    rw [SmallPole, Badge.pole_smul] at h3
    exact h2.symm.trans h3

  rw [← Lats.pt_std, latSpace.translateCoords,Lats.within_pt] at hh
  exact (Gauge.bounded_laurent_map_iff (algebraMap R.k A).injective ..).mp
    ((Lats.within_ghost_iff ..).mp hh)

private lemma picked_unique (hA : IsField A) (p : (hi.reed i Unit).Y A)
    {w w'} (e : palette.Picked p w ()) (d : palette.Picked p w' ()) : w = w' := by
  let := hA.toField
  have eq := palette.single p (𝟙 A) ⊥ w w' e.choose d.choose
    (by rw [e.color]; simp) (by rw [d.color]; simp)
  obtain ⟨ψ,g⟩ := exists_liftResidue ⊥ (𝟙 A) hA ⊥ (Subsingleton.elim _ _)
  simpa [← Space.map_comp, g] using congrArg ((hi.piece i).map ψ) eq

private lemma letter_gets [PerfectRing A R.p] (hA : IsField A)
    (y : T.Y A) (x : Badge S A) (v : Ray T hi i)
    (w : hi.piece i A) (n : hi.Named i x w) (pick : Ray.Gets v y w)
    {j : R.JAll} (d : lo.Letter hi i j (α := Unit) some)
    (z : lo.piece i A) :
    Ray.Gets (v.trans d.leg) y z ↔ lo.Named i (j⁻¹ • x) z := by
  obtain ⟨L,h1,h2⟩ := d.link hA (v.f.app y) x (n.low.trans pick.over.symm)
  show palette.Picked (d.leg.f.app _) z () ↔ _
  rw [h1 z _, h2, mul_inv_cancel, one_smul]
  constructor

  · rintro ⟨w',⟨⟩,-,e,t⟩
    obtain rfl := picked_unique hA _ pick t
    exact ⟨_,e,n⟩
  · rintro ⟨w',e,n'⟩
    obtain rfl := n.unique n'
    exact ⟨_,(),rfl,e,pick⟩

open Classical in
@[expose] public def lit (c : Set D.D) (d : D.Stone) (P : Finset R.JAll) : Finset R.JAll :=
  P.filter (fun j => op j • d ∈ D.plaques.extend c)

variable [ReelBase R] {c : Set D.D} {P : Finset R.JAll} {I : Finset ℤ}

@[expose] public def Aligned (r : ℕ) (u : I → Ray T lo i) (v : Ray T hi i)
    (c : Set D.D) (d : D.Stone) [PerfectRing A R.p] (y : T.Y A) : Prop :=
  ∃ x : Badge S A, SmallPole r i x ∧
    (∀ δ : I, (u δ).f.app y = (lo.part i c δ).pick x.inspector d) ∧
    ∃ w, hi.Named i x w ∧ Ray.Gets v y w


private lemma Aligned.map [PerfectRing A R.p] [PerfectRing B R.p] {u : I → Ray T lo i}
    {v : Ray T hi i} {y : T.Y A} {d : D.Stone} (e : Aligned r u v c d y) (φ : A ⟶ B) :
    Aligned r u v c d (T.Y.map φ y) := by
  obtain ⟨x,p,eu,w,n,pick⟩ := e
  refine ⟨x.map φ,?_,?_,_,n.map φ,?_⟩
  · rw [SmallPole]
    rw [Badge.map_pole]
    exact (S.coreSub r i).map φ p
  · intro δ
    rw [Hom.naturality,eu,Scan.map,Badge.map_inspector]
  · rw [Ray.Gets,Hom.naturality]
    exact palette.Picked.map pick φ

variable [Subsingleton R.I] [Lamp.AllocationLaw R]
open Lamp

private lemma comparison (le : V ≤ R.keystone l.t)
    (coin : D.plaques.Coin V (R.border a) c)
    (cover : Covers V (a+r) P) (rows : R.band a ⊆ I)
    (u : I → Ray T lo i) (v : Ray T hi i) (d : D.Stone)
    (L : ∀ j : lit c d P, lo.Letter hi i j (α := Unit) some)
    {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (y : T.Y (CommAlgCat.of R.k K)) (e : Aligned r u v c d y) (z) :
    Match u (fun j => v.trans (L j).leg) y z := by
  obtain ⟨x,p,eu,w,n,pick⟩ := e

  classical
  let M := lo.partMark i c x z d
  let s : I := ⟨_, rows (lo.sector_band i (point z ⊥))⟩
  have hu δ : Ray.Gets (u δ) y z ↔ M.Nonempty ∧ s = δ := by
    rw [Ray.Gets, eu, AllocationLaw.picked lo i le coin x d z]
    exact and_congr_right (fun _ => by symm; exact Subtype.ext_iff)
  have hj (j : lit c d P) := Finset.mem_filter.mp j.property
  have hv j : Ray.Gets (v.trans (L j).leg) y z ↔ (j:R.JAll) ∈ M := by
    rw [letter_gets (Field.toIsField K) y x v w n pick (L j)]
    exact (and_iff_left (hj j).2).symm
  have hk {j k} (g : j ∈ M) : k ∈ M ↔ j⁻¹ * k ∈ V := by
    exact (by simpa only [mul_inv_cancel_left] using
      AllocationLaw.coset lo i le coin (Field.toIsField K) x d z g (j⁻¹*k))
  refine ⟨⟨fun δ ε f g => ((hu δ).mp f).2.symm.trans ((hu ε).mp g).2,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨δ,g⟩
    obtain ⟨j,pj⟩ := ((hu δ).mp g).1
    obtain ⟨k,pk,m⟩ := cover.1 j (bounded_of_names x p pj.1)
    have km := (hk pj).mpr m
    exact ⟨⟨k, Finset.mem_filter.mpr ⟨pk, km.2⟩⟩,(hv _).mpr km⟩

  · intro j k pj pk
    exact Subtype.ext (cover.2 j (hj j).1 k (hj k).1
      ((hk ((hv j).mp pj)).mp ((hv k).mp pk)))
  · rintro ⟨j,g⟩
    exact ⟨s, (hu s).mpr ⟨⟨j,(hv j).mp g⟩,rfl⟩⟩

omit [ReelBase R] [Subsingleton R.I] [AllocationLaw R] in
private lemma acfield (B : R.Alg) (hB : IsField B) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R.k K) (_ : PerfectRing K R.p) (_ : IsAlgClosed K),
      Nonempty (B ⟶ CommAlgCat.of R.k K) := by
  let := hB.toField
  let K := AlgebraicClosure B
  have : CharP K R.p := charP_of_injective_algebraMap (algebraMap R.k K).injective _
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k B K)⟩⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

/-- Sum of translates (cycle class convention; bounded calculation). -/
@[expose] public def total (Q : Finset R.JAll) (allow : ∀ j ∈ Q, (j i).Allows a b)
    (x : S.Scroll i a) : S.Scroll i b :=
  ∑ j : Q, x.post (bounded.translate _ (allow j j.property)) rfl

/-- Supported comparison on a single test. -/
@[expose] public def BillMatch (u : I → Ray T lo i) (v : Ray T hi i)
    (Q : Finset R.JAll) (allow : ∀ j ∈ Q, (j i).Allows a b) : Prop :=
  ∃ le : ∀ δ, cap (u δ) ⊆ cap v,
    ∀ (s : Seat T) (bv : cap v ⊆ s.cap) (e) (x : S.Scroll i a),
      (∑ δ, (bill s (u δ) ((le δ).trans bv)).pull (lo.legend i e x)) =
        (bill s v bv).pull (hi.legend i e (total Q allow x))

/-- Open neighborhood comparison. -/
@[expose] public def Fusion (u : I → Ray T lo i) (v : Ray T hi i)
    (r : ℕ) (c : Set D.D) (P Q : Finset R.JAll)
    (allow : ∀ j ∈ Q, (j i).Allows a b) : Prop :=
  ∃ U : Set T.Y.Pt, IsOpen U ∧ T.act.gd.Stable U ∧
    (∀ d : D.Stone, lit c d P = Q → ∀ {A : R.Alg} [PerfectRing A R.p] (y : T.Y A),
      Aligned r u v c d y → ∀ p, point y p ∈ U) ∧
    ∀ {F : Reed S} (g : F.Map T), range (ptMap g.f) ⊆ U →
      BillMatch (fun δ => g.trans (u δ)) (g.trans v) Q allow

variable [ReelLegible R] [Mint.EAPI R.k]

omit [Subsingleton R.I] [AllocationLaw R] in
private lemma billMatch
    (u : I → Ray T lo i) (v : Ray T hi i)
    (Q : Finset R.JAll) (allow : ∀ j ∈ Q, (j i).Allows a b)
    (L : ∀ j : Q, lo.Letter hi i j (α := Unit) some)
    (law : ∀ j e x, (L j).map.pull (lo.legend i e x) =
      hi.legend i e (x.post (bounded.translate _ (allow j j.property)) rfl))
    (e : Full u (fun j => v.trans (L j).leg)) :
    BillMatch u v Q allow := by
  have sub (j : Q) : cap (v.trans (L j).leg) ⊆ cap v := by
    intro y h
    apply (L j).sub
    simpa [cap, Reed.Map.trans] using h
  refine ⟨e.sub sub,fun s bv m x => ?_⟩
  rw [e.agree s (fun j => (sub j).trans bv), total, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : bill s (v.trans (L j).leg) ((sub j).trans bv) = (bill s v bv).trans (L j).map :=
    Seat.trans s (band hi i Unit) (band lo i Unit) v (L j).leg bv (L j).sub _
  rw [eq, Node.Map.pull_trans, law]

/-- After finitely high upgrade, any measured picker grid comparison.
The upgrade can be chosen independently of the target reed (e.g. price rig)
and of the labels themselves. -/
public lemma star (lo : l.Valid S a) (i : R.I)
    (P : Finset R.JAll) (allow : ∀ j ∈ P, (j i).Allows a b) :
    ∀ᶠ H : Eon in atTop, ∀ (hi : H.Valid S b)
      (r : ℕ) (D : Setting R) (V : Subgroup R.JAll) (c : Set D.D)
      (Q : Finset R.JAll) (f : Q ⊆ P) (I : Finset ℤ),
      V ≤ R.keystone l.t → D.plaques.Coin V (R.border a) c →
      Covers V (a+r) P → R.band a ⊆ I →
      ∀ (T : Reed S) (u : I → Ray T lo i) (v : Ray T hi i),
        Fusion u v r c P Q (fun j hj => allow j (f hj)) := by
  filter_upwards [eventually_all.mpr fun j : P => lo.exists_letter i j (allow _ j.property)] with
    H letters hi r D V c Q f I le coin cover rows T u v
  choose L law using fun j : Q => letters ⟨j,f j.property⟩ hi
  obtain ⟨U,o,t,w,z⟩ := open_match u (fun j => v.trans (L j).leg)
  refine ⟨U,o,t,?_,?_⟩
  · rintro d rfl A _ y e
    refine z y (fun B hB φ => ?_)
    obtain ⟨K,_,_,_,_,⟨ψ⟩⟩ := acfield B hB
    exact ⟨_, Field.toIsField K, ψ, comparison le coin cover rows u v d L _ (e.map _)⟩

  · intro F g h
    refine billMatch _ _ _ _ L law (fun A hA y k => ?_)
    let := hA.toField
    exact w hA (g.f.app y) ⊥ (h ⟨point y ⊥,ptMap_point ..⟩) k

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stars
