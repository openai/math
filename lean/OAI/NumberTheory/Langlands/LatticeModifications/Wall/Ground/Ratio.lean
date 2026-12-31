module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import OAI.NumberTheory.Langlands.AG.SpacePoint
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-!
# Specializing the ratio between two markings

A Frobenius-fixed rational gauge specializes into the ground remarking
group continuously: its digits satisfy finite Frobenius-period
equations and therefore specialize locally constantly into the
algebraically closed constant field.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
open _root_.OAI.NumberTheory.Langlands.Witt AG Space CategoryTheory Polynomial Filter Topology
open scoped Laurent.PAdic

variable (G : Ground) {A B : G.Alg}

private lemma slices (x : A) (q : ℕ) (hq : 1 < q) (hx : x^q = x) :
    ∃ u : PrimeSpectrum A → G.k, (∀ t, ∀ᶠ s in 𝓝 t, u s = u t) ∧
    ∀ {B : G.Alg} [IsDomain B] (f : A ⟶ B),
      f x = algebraMap G.k B (u (primeMap f ⊥)) := by
  let P : Polynomial G.k := X ^ q - X
  have hP : P ≠ 0 := sub_ne_zero.mpr <| ne_of_apply_ne natDegree <| by simp [hq.ne']
  have val {B : G.Alg} [IsDomain B] (f : A ⟶ B) (a : G.k) :
      x - algebraMap G.k A a ∈ (primeMap f ⊥).asIdeal ↔ f x = algebraMap G.k B a := by
    change f.hom (x-_) = 0 ↔ _
    rw [map_sub, f.hom.commutes, sub_eq_zero]

  have e (t : PrimeSpectrum A) :
      ∃ a ∈ P.roots, x - algebraMap G.k A a ∈ t.asIdeal := by
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    have hn := Polynomial.map_ne_zero (f := algebraMap G.k K) hP
    have r : f x ∈ (P.map (algebraMap G.k K)).roots :=
      (mem_roots hn).mpr (by simp [P, IsRoot.def, ← map_pow, hx])
    rw [(IsAlgClosed.splits P).roots_map] at r
    obtain ⟨a,ha,r⟩ := Multiset.mem_map.mp r
    exact ⟨a,ha,(val f a).mpr r.symm⟩
  classical
  choose u hu h using e
  refine ⟨u,fun t ↦ ?_,fun f ↦ (val f _).mp (h _)⟩
  have small : ∀ᶠ s in 𝓝 t, ∀ a ∈ P.roots.toFinset,
      x - algebraMap G.k A a ∈ s.asIdeal → a = u t := by
    apply (eventually_all_finite P.roots.toFinset.finite_toSet).mpr
    intro a _
    by_cases ha : a = u t
    · exact .of_forall fun _ _ ↦ ha
    refine mem_of_superset
      ((PrimeSpectrum.isClosed_zeroLocus {x-algebraMap G.k A a}).isOpen_compl.mem_nhds ?h) ?_
    swap
    · intro s hs e; exact (hs (Set.singleton_subset_iff.mpr e)).elim
    intro he
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    exact ha ((algebraMap G.k K).injective
      (((val f a).mp (he rfl)).symm.trans ((val f _).mp (h _))))
  exact small.mono fun s hs ↦ hs _ (by simp [hu]) (h s)

variable [PerfectRing A G.p]

private lemma coord (x : Laurent G.p A) (q : ℕ) (hq : 1 < q)
    (hx : ∀ i, x.digit i ^ q = x.digit i) :
    ∃ u : PrimeSpectrum A → Laurent G.p G.k, Continuous u ∧
    ∀ {B : G.Alg} [PerfectRing B G.p] [IsDomain B] (f : A ⟶ B),
      Laurent.map f.hom.toRingHom x =
        Laurent.map (algebraMap G.k B) (u (primeMap f ⊥)) := by
  choose d c h using fun i ↦ slices G _ q hq (hx i)
  obtain ⟨N,hN⟩ := x.eventually_digit_zero
  have tail (t) (i) (hi : i < N) : d i t = 0 := by
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    apply (algebraMap G.k (CommAlgCat.of G.k K)).injective
    rw [← h i f,hN _ hi,map_zero,map_zero]
  choose u hu using fun t ↦ Laurent.exists_digit (p := G.p) _ ⟨N,tail t⟩
  refine ⟨u, continuous_iff_continuousAt.mpr fun t ↦
    (Laurent.nhds_basis_fil _).tendsto_right_iff.mpr fun a _ ↦ ?_,fun f ↦ ?_⟩
  · have hi := (eventually_all_finite (Set.finite_Ico N a)).mpr
      (fun i _ ↦ c i t)
    refine hi.mono fun s hs ↦ Laurent.fil_sub_iff.mpr fun i ia ↦ ?_
    rw [hu,hu]
    rcases lt_or_ge i N with e|e
    · rw [tail _ _ e, tail _ _ e]
    exact hs i ⟨e,ia⟩
  · refine Laurent.ext_digit fun i ↦ ?_
    rw [Laurent.digit_map,Laurent.digit_map,hu]
    exact h i f

private lemma entry (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.J G.p A G.n G.σ) (e : G.E) :
    ∃ u : PrimeSpectrum A → Matrix (Fin G.n) (Fin G.n) (Laurent G.p G.k), Continuous u ∧
    ∀ {B : G.Alg} [PerfectRing B G.p] [IsDomain B] (f : A ⟶ B),
      (G.ratMap f (J.gauge x) e).val =
        (Laurent.map (algebraMap G.k B)).mapMatrix (u (primeMap f ⊥)) := by
  let m := orderOf G.σ
  have step i j k (n : ℕ) :
      ((J.gauge x e).val i j).digit k ^ G.p ^ n =
        ((J.gauge x ((G.σ ^ n) e)).val i j).digit k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, pow_succ' G.σ, Equiv.Perm.mul_apply,
        ← J.fixed_entry, Laurent.digit_frob]
  choose u hu h using fun i j ↦
    coord G ((J.gauge x e).val i j) (G.p ^ m)
      (one_lt_pow₀ (Fact.out : G.p.Prime).one_lt (orderOf_pos _).ne')
      (fun k ↦ by rw [step, pow_orderOf_eq_one]; rfl)
  refine ⟨fun t ↦ Matrix.of (fun i j ↦ u i j t), continuous_matrix hu, fun f ↦ ?_⟩
  ext i j
  exact h i j f

private lemma laurentInj (B : G.Alg) [PerfectRing B G.p] [Nontrivial B] :
    Function.Injective (Laurent.map (p := G.p) (algebraMap G.k B)) :=
  RingHom.injective _

public lemma ratConst_injective (B : G.Alg) [PerfectRing B G.p] [Nontrivial B] :
    Function.Injective (G.ratConst B) :=
  (Gauge.map_injective (laurentInj G B)).comp J.gauge_injective

private lemma perEntry (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.J G.p A G.n G.σ) (e : G.E) :
    ∃ u : PrimeSpectrum A → (Matrix (Fin G.n) (Fin G.n) (Laurent G.p G.k))ˣ, Continuous u ∧
    ∀ {B : G.Alg} [PerfectRing B G.p] [IsDomain B] (f : A ⟶ B),
      (G.ratMap f (J.gauge x) e).val =
        (Laurent.map (algebraMap G.k B)).mapMatrix (u (primeMap f ⊥)).val := by
  obtain ⟨u,c,h⟩ := entry G x e
  obtain ⟨v,d,g⟩ := entry G x⁻¹ e
  have inv t : u t * v t = 1 ∧ v t * u t = 1 := by
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    have inj : Function.Injective ((Laurent.map (p := G.p)
        (algebraMap G.k (CommAlgCat.of G.k K))).mapMatrix (m := Fin G.n)) :=
      fun a b e ↦ Matrix.ext fun i j ↦ laurentInj G _ (congrArg (fun m : Matrix _ _ _ ↦ m i j) e)
    constructor <;> apply inj <;> rw [map_mul,map_one,← h f,← g f,map_inv,map_inv,Pi.inv_apply] <;> simp
  exact ⟨fun t ↦ ⟨_,_,(inv t).1,(inv t).2⟩,Units.continuous_iff.mpr ⟨c,d⟩,h⟩

public lemma ratio_exists {g} (h : G.ratF A g = g) :
    ∃ u : PrimeSpectrum A → G.J, Continuous u ∧
    ∀ {B : G.Alg} [PerfectRing B G.p] [IsDomain B] (f : A ⟶ B),
      G.ratMap f g = G.ratConst B (u (primeMap f ⊥)) := by
  choose v c e using perEntry G (J.mk _ h)
  let D := baseAlg G.k
  let a : PrimeSpectrum A → G.RatGauge D := fun t i ↦ v i t
  have map {B : G.Alg} [PerfectRing B G.p] [IsDomain B] (f : A ⟶ B) :
      G.ratMap (fromBase B) (a (primeMap f ⊥)) = G.ratMap f g :=
    funext fun i ↦ Units.ext (e i f).symm
  have fix t : G.ratF D (a t) = a t := by
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    have inj : Function.Injective (G.ratMap (fromBase (CommAlgCat.of G.k K))) :=
      Gauge.map_injective (laurentInj G _)
    apply inj
    rw [ratMap_F,map,← G.ratMap_F,h]
  exact ⟨fun t ↦ J.mk _ (fix t),
    J.embedding_gauge.isInducing.continuous_iff.mpr (continuous_pi c),fun f ↦ (map f).symm⟩

public lemma rat_ext {g g' : G.RatGauge A}
    (h : ∀ {B : G.Alg} [PerfectRing B G.p], IsField B →
      ∀ (f : A ⟶ B), G.ratMap f g = G.ratMap f g') :
    g = g' := by
  ext i r s
  apply Laurent.ext_digit
  intro j
  apply sub_eq_zero.mp
  have hz (t : PrimeSpectrum A) :
      ((g i).val r s).digit j - ((g' i).val r s).digit j ∈ t.asIdeal := by
    obtain ⟨K,_,_,_,_,f,rfl⟩ := residuePerfect G.p t
    change f.hom.toRingHom (_-_) = 0
    rw [map_sub,← Laurent.digit_map,← Laurent.digit_map]
    change (((G.ratMap f g) i).val r s).digit j -
      (((G.ratMap f g') i).val r s).digit j = 0
    rw [h (Field.toIsField _) f,sub_self]
  apply perfect_zero G.p
  intro K _ _ _ f
  exact hz (PrimeSpectrum.comap f ⊥)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
