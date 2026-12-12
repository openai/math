module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameHT
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameInertia
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Specialize

/-!
# Tame at a prime: criterion

Here we finish the period calculation and combine it with
the interpolation. It remains to handle threshold computation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Deep Arith.Local

local notation "gm" => GeneralLinearGroup.map

variable {p : Nat.Primes} {N L : ℕ}

namespace Tame

def U.red (p : Nat.Primes) : U p →+* kbar p :=
  (IsLocalRing.residue _).comp
    (algebraMap (U p) (integers (Qpbar p)))

theorem U.red_zp (x : ℤ_[p]) : U.red p (algebraMap ℤ_[p] (U p) x) = Zp_kbar p x :=
  DFunLike.congr_fun (Zp_charP_unique p ((U.red p).comp (algebraMap _ _)) _) x

theorem U.reduce (x : U p) : J.reduce p (algebraMap (U p) (Qpbar p) x) = U.red p x :=
  reduce_coe p (algebraMap (U p) (integers (Qpbar p)) x)

theorem U.jet (v : U p) : U.toBD p v ∈ BD.jetInt p L :=
  BD.jetInt_unram L v

section

local notation "Jet" => BD.jetInt p L

private def uJet (p : Nat.Primes) (L : ℕ) : U p →+* BD.jetInt p L :=
  (U.toBD p).codRestrict (BD.jetInt p L) U.jet

private theorem spec_u (s : Cut.Good p L) {F : GQp p} (hf : IsGeoFrob F p) (v : U p) :
    BD.specialize s.le (uJet p L v) = s.coeff (F • U.red p v) := by
  refine (BD.specialize_unram s.le hf v).trans ?_
  let w := F • v
  have : F • U.red p v = U.red p w := by
    rw [U.red, RingHom.comp_apply, RingHom.comp_apply, ← IsLocalRing.ResidueField.residue_smul]
    rfl
  rw [this, U.red, RingHom.comp_apply,
    s.coeff_residue _ (show _ from U.unram w)]
  rfl

private def tJet (L : ℕ) (e : BasisTate p) : BD.jetInt p L :=
  ⟨BD.t e, BD.jetInt_t e⟩

private def zeta (g : inertia p) : U p :=
  algebraMap ℤ_[p] (U p) (cyc p g.val)

private theorem t_change (e : BasisTate p) (g : inertia p) :
    BD.act g.val (BD.t e) = U.toBD p (zeta g) * BD.t e := by
  rw [U.toBD, zeta, RingHom.comp_apply, U.zp]
  exact congrArg Units.val (act_tUnit g.val e)

private theorem frame_exists
    (s : Cut.Good p L) (l : 3 ≤ L) (e : BasisTate p) :
    ∃ frame : SpecialFrame p L,
      BD.specialize s.le (tJet L e) = frame.t ∧
      (∀ v, BD.specialize s.le (uJet p L v) = frame.good.coeff (frame.back (U.red p v))) ∧
      ∀ g, frame.back (U.red p (zeta g)) = (frame.χ g).val := by
  obtain ⟨F, hf⟩ := exists_geoFrob p
  let back : kbar p →+* kbar p := MulSemiringAction.toRingHom _ _ F
  let r := back.comp ((U.red p).comp (algebraMap ℤ_[p] (U p)))
  let χ (g : inertia p) := Units.map r.toMonoidHom (cyc p g.val)
  refine ⟨⟨s, back, hf.res_eq, BD.specialize s.le (tJet L e), χ,
    ?_, BD.specialize_t s.le (l.trans s.le) (by omega) e, ?_⟩,
    rfl, spec_u s hf, fun _ => rfl⟩
  · intro g
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact DFunLike.congr_fun (Zp_charP_unique p ((frobenius _ p.val).comp r) r) (cyc p g.val).val
  · intro g
    rw [← BD.specialize_act s.le _ (y := uJet p L (zeta g) * tJet L e) (t_change e g),
      map_mul, spec_u s hf]
    rfl

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem mat_smul {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) (y : Matrix n n R) :
    (a • y).map f = f a • y.map f :=
  Matrix.map_smul' _ _ _ (map_mul f)

omit [Fintype n] in
private theorem mat_one {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one _ f.map_zero f.map_one

private theorem prod_specialize (h : L ≤ p.val) (e : BasisTate p)
    (Y : GL n (BD p))
    (y y' : Matrix n n Jet)
    (hy : y.map (Jet).subtype = BD.t e ^ N • Y.val)
    (hy' : y'.map (Jet).subtype = BD.t e ^ N • (Y⁻¹).val) :
    y.map (BD.specialize h) * y'.map (BD.specialize h) =
      BD.specialize h (tJet L e) ^ (2 * N) • 1 := by
  have inv : y * y' = tJet L e ^ (2 * N) • 1 := by
    apply Matrix.map_injective (Jet).subtype_injective
    beta_reduce
    rw [Matrix.map_mul, hy, hy', smul_mul_assoc, mul_smul_comm, Units.mul_inv,
      mat_smul, map_pow, mat_one, smul_smul, two_mul, pow_add]
    rfl
  rw [← Matrix.map_mul, inv, mat_smul, map_pow, mat_one]

private theorem act_specialize (h : L ≤ p.val) (e : BasisTate p)
    (Y : GL n (BD p)) (y : Matrix n n Jet)
    (hy : y.map (Jet).subtype = BD.t e ^ N • Y.val)
    (frame : SpecialFrame p L)
    (spec : ∀ v, BD.specialize h (uJet p L v) = frame.good.coeff (frame.back (U.red p v)))
    (g : inertia p) (chi : frame.back (U.red p (zeta g)) = (frame.χ g).val)
    (M : Matrix n n (U p))
    (eq : Y.val.map (BD.act g.val).toRingHom = M.map (U.toBD p) * Y.val)
    (V : inertia p → GL n (kbar p))
    (red : M.map (U.red p) = (V g).val) :
    (y.map (BD.specialize h)).map (Cut.act g.val) =
      (frame.twist N V g).map frame.good.coeff * y.map (BD.specialize h) := by
  let D := zeta g ^ N • M
  have ty : (D.map (uJet p L) * y).map (Jet).subtype =
      (y.map (Jet).subtype).map (BD.act g.val).toRingHom := by
    rw [Matrix.map_mul, hy, mat_smul (BD.act g.val).toRingHom, map_pow, eq]
    change D.map (U.toBD p) * _ = BD.act g.val (BD.t e) ^ N • _
    rw [t_change, mul_pow]
    unfold D
    rw [mat_smul, map_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  have eq' : (D.map (uJet p L)).map (BD.specialize h) =
      (frame.twist N V g).map frame.good.coeff := by
    refine Eq.trans (b := ((D.map (U.red p)).map frame.back).map frame.good.coeff) ?_ ?_
    · exact Matrix.ext fun _ _ => spec _
    · unfold D
      rw [mat_smul, red, mat_smul, map_pow, map_pow, chi]
      rfl
  rw [← eq', ← Matrix.map_mul]
  symm
  exact Matrix.ext fun i j => BD.specialize_act h g.val (Matrix.ext_iff.mpr ty.symm i j)

private theorem val_specialize (h : L ≤ p.val) (e : BasisTate p) (hn : 2 * N ≤ L)
    {x} {w : ℤ} (bound : |w| ≤ N) (hx : x ∈ BD.fil p w)
    {z : Jet} (hz : (z : BD p) = BD.t e ^ N * x) :
    ((N : ℝ) + w) / (p.val : ℝ) ≤ (BD.specialize h z).val := by
  rw [abs_le] at bound
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (N : ℤ) + w by omega)
  rw [show (N : ℝ) + w = m by exact_mod_cast hm]
  exact BD.specialize_fil h (by omega)
    (by rw [hz, ← hm]; exact BD.mul_fil (BD.t_pow_fil _ _) hx)

/-- Specialize positive twists of Y and its inverse to get a pair. -/
theorem BdPeriod.hasPair {w : n → ℤ} {M : inertia p → Matrix n n (U p)}
    (period : BdPeriod w N L M)
    (h : L ≤ p.val) (room : precision N (Fintype.card n) ≤ L)
    (bound : ∀ j, |w j| ≤ N)
    {V : inertia p → GL n (kbar p)}
    (red : ∀ g, (M g).map (U.red p) = (V g).val) :
    HasPair L V w := by
  obtain ⟨e, Y, ⟨col, row⟩, jet, act⟩ := period
  have len := (eight_le_precision ..).trans room
  have hn := (two_mul_le_precision ..).trans room
  obtain ⟨f, t, u, chi⟩ := frame_exists ⟨by omega, h⟩ (by omega) e
  let y : Matrix n n Jet := .of fun i j => ⟨_, jet (false, i, j)⟩
  let y' : Matrix n n Jet := .of fun i j => ⟨_, jet (true, i, j)⟩
  refine ⟨f, N, y.map (BD.specialize h), y'.map (BD.specialize h), bound, room, ?_, ?_, ?_, ?_⟩
  · exact fun i j => val_specialize h e hn (bound j) (col i j) rfl
  · intro i j
    rw [sub_eq_add_neg, ← Int.cast_neg]
    exact val_specialize h e hn (by rw [abs_neg]; exact bound j) (row j i) rfl
  · rw [← t]
    exact prod_specialize h e Y y y' rfl rfl
  exact fun g => act_specialize h e Y y rfl f u g (chi g) (M g) (act g) V (red g)

end

end Tame

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} {ρ : GK K →* GL n ZHat} {G : Model n}
  {μ : Cochar n qbar} {z : GL n qbar}
variable {c : Cover G} {μ' : Cochar (Fin c.m) qbar}
variable {ι : qbar →+* Qpbar p}

section
open IsLocalRing

local notation "O" => integers (Qpbar p)
private theorem transport_basis
    (int : IsInt (μ.map ι).2) :
    ∃ α : Cochar n O,
      α.map (residue O) = μ.red p ι ∧
      α.map ((pEmbedAlg p ι).comp (O).subtype) = μ.base ℂ := by
  obtain ⟨u, hu⟩ := int
  refine ⟨(μ.1, u), Prod.ext rfl ?_, Prod.ext rfl ?_⟩
  · change _ = reduceGL p (μ.map ι).2
    rw [← hu, reduceGL_subtype]
    rfl
  · change gm (pEmbedAlg p ι) (gm (O).subtype u) = _
    rw [hu]
    exact Units.ext <| Matrix.ext fun _ _ => pEmbedAlg_ι ..

/-- If the cocharacters have integral basis data, then
lifting compatibility persists for their reductions. -/
theorem Cover.IsLift.reduce_eval (good : c.Good) (lift : c.IsLift μ μ')
    (int : IsInt (μ.map ι).2) (int' : IsInt (μ'.map ι).2)
    (x : (kbar p)ˣ) :
    (μ'.red p ι).hom x ∈ c.H.pts (kbar p) ∧ c.q ((μ'.red p ι).hom x) = (μ.red p ι).hom x := by
  let f := (pEmbedAlg p ι).comp (O).subtype
  have hi : Function.Injective f := (pEmbedAlg p ι).injective.comp (O).subtype_injective
  have hom := good.iso.of_injective f hi
  obtain ⟨α, er, ec⟩ := transport_basis int
  obtain ⟨β, fr, fc⟩ := transport_basis int'
  obtain ⟨y, rfl⟩ := surjective_units_map_of_local_ringHom
    (residue O) residue_surjective inferInstance x
  have mem : β.hom y ∈ c.H.pts O := (c.H.map_mem_iff f hi).mp (by
    rw [Cochar.map_hom, fc]; exact lift.mem _)
  have q : c.q (β.hom y) = α.hom y := by
    apply show Function.Injective (GeneralLinearGroup.map (n := n) f) from
      Units.map_injective (Matrix.map_injective hi)
    rw [← hom.q_map _ mem, Cochar.map_hom, fc, lift.q_eq, Cochar.map_hom, ec]
  rw [← er, ← fr, ← Cochar.map_hom, ← Cochar.map_hom, hom.q_map _ mem, q]
  exact ⟨c.H.map_mem _ mem, rfl⟩

end

/-! ## Criterion -/

namespace Tame

def Clean (ι : qbar →+* Qpbar p) (x : qbar) : Prop :=
  ‖ι x‖ ≤ 1 ∧ ι x ∈ unram p

def CleanGL (ι : qbar →+* Qpbar p) (x : GL n qbar) : Prop :=
  ∀ i, Clean ι (glEntries x i)

private theorem clean_exists {x} (hx : Clean ι x) :
    ι x ∈ Set.range (algebraMap (U p) (Qpbar p)) :=
  ⟨⟨⟨_, hx.2⟩, hx.1⟩, rfl⟩

private theorem clean_existsGL {x : GL n qbar} (hx : CleanGL ι x) :
    ∃ y, gm (algebraMap (U p) (Qpbar p)) y = gm ι x := by
  exact exists_GL_map _ (Subtype.val_injective.comp Subtype.val_injective) _
    (by rw [glEntries_map]; exact fun i => clean_exists (hx i))

theorem CleanGL.int {x : GL n qbar} (hx : CleanGL ι x) : IsInt (gm ι x) :=
  isInt_iff.mpr (by rw [glEntries_map]; exact fun i => (hx i).1)

theorem CleanGL.fixed {x : GL n qbar} (hx : CleanGL ι x) :
    ∀ g ∈ inertia p, gm g.toRingHom (gm ι x) = gm ι x := by
  obtain ⟨y, hy⟩ := clean_existsGL hx
  rw [← hy]
  exact fun g hg => Units.ext <| Matrix.ext fun _ _ => U.fixed hg _

variable {m : Type} [DecidableEq m] [Fintype m] {d : ℕ}

def CleanTest (ι : qbar →+* Qpbar p) (r : Test n m d qbar) : Prop :=
  (∀ a i j, Clean ι (r.1 a i j)) ∧ CleanGL ι r.2

def reduceTest (ι : qbar →+* Qpbar p) (r : Test n m d qbar) : Test n m d (kbar p) :=
  (fun a => (r.1 a).map (fun x => reduce p (ι x)), reduceGL p (gm ι r.2))

omit [DecidableEq n] [Fintype n] in
private theorem clean_existsTest {r : Test n m d qbar} (hr : CleanTest ι r) :
    ∃ u : Test n m d (U p),
      u.map (algebraMap (U p) (Qpbar p)) = r.map ι ∧
      u.map (U.red p) = reduceTest ι r := by
  obtain ⟨b, hb⟩ := clean_existsGL hr.2
  choose f hf using fun a i j => clean_exists (hr.1 a i j)
  refine ⟨(fun a => .of (f a), b), Prod.ext (funext fun a => Matrix.ext (hf a)) hb,
    Prod.ext ?_ ?_⟩
  · refine funext fun a => Matrix.ext fun i j => ?_
    exact (U.reduce (f a i j)).symm.trans (congrArg _ (hf a i j))
  · change _ = reduceGL p (gm ι r.2)
    rw [← hb]
    exact (reduceGL_subtype p (gm (algebraMap (U p) (integers (Qpbar p))) b)).symm

/-- A common size bound (test degrees, dimensions, weights and
degrees in the group equations). -/
structure Enough (G : Model n) (μ : Cochar n qbar) (s : Signature) (D : ℕ) : Prop where
  one : 1 ≤ D
  eqn : ∀ P ∈ G.eqns, P.totalDegree ≤ D
  degree : ∀ i, s.degree i ≤ D
  card : Fintype.card n ≤ D
  dim : ∀ i, s.dim i ≤ D
  weight : ∀ j, |μ.1 j| ≤ D
  weights : ∀ i j, |s.weights i j| ≤ D

def twist (N D : ℕ) := N * D + D

def lengthNeeded (N D : ℕ) := precision (twist N D) D

def cost (N D : ℕ) := max (2 * (D * lengthNeeded N D) + 1) (lengthNeeded N D)

section
variable {D : ℕ} {β : inertia p →* GL n ℤ_[p]}
variable (large : cost N D < p.val) (data : ILabelled G μ N (lengthNeeded N D) ι β)
variable (grp : G.IsGroup (BD p)) (mem : ∀ g, β g ∈ G.pts ℤ_[p])
include large data grp mem

private theorem pair
    (r : Test n m d (U p)) (w : m → ℤ)
    (valid : (r.map (U.toBD p)).Valid w G ((μ.map ι).base (BD p)))
    (card : Fintype.card m ≤ D)
    (deg : d ≤ D)
    (weight : ∀ j, |w j| ≤ D)
    {V : inertia p → GL m (kbar p)}
    (red : ∀ g, (r.map (U.red p)).eval ((red p).comp β g)⁻¹ = (V g).val) :
    HasPair (lengthNeeded N D) V w := by
  have period := data.period (N := twist N D) U.jet grp mem
    valid ((Nat.mul_le_mul_left _ deg).trans (Nat.le_add_right _ _))
  refine period.hasPair ((le_max_right ..).trans large.le) (precision_mono le_rfl card)
    (fun j => (weight j).trans (Int.ofNat_le.mpr (Nat.le_add_left _ _))) ?_
  intro g
  have hu : gm (U.red p) (gm (algebraMap ℤ_[p] (U p)) (β g)) = (J.red p).comp β g :=
    Units.ext <| Matrix.ext fun _ _ => U.red_zp _
  rw [GalMat, Test.eval_map, map_inv, hu, red]

theorem below_labelled
    (hμ : ∀ t, ((μ.map ι).base (BD p)).hom t ∈ G.pts (BD p))
    {s : Signature} (r : s.Family n qbar)
    (sep : s.Separates (fun i => (r i).map (algebraMap qbar ℂ)) G (μ.base ℂ))
    (enough : Enough G μ s D)
    (cm : CleanGL ι μ.2)
    (cr : ∀ i, CleanTest ι (r i))
    (spread : s.Separates (fun i => reduceTest ι (r i)) G (μ.red p ι)) :
    ∃ ν, Below G p (tameLevel n) ((red p).comp β).range (μ.red p ι) ν := by
  refine below_of_periods (L := lengthNeeded N D) mem spread enough.one enough.eqn enough.degree
    ((le_max_left ..).trans_lt large) ?_ ?_
  · obtain ⟨u, eu⟩ := clean_existsGL cm
    let α : Cochar n (U p) := (μ.1, u)
    have eq : α.map (U.toBD p) = (μ.map ι).base (BD p) :=
      Prod.ext rfl (congrArg (gm (algebraMap (Qpbar p) (BD p))) eu)
    refine pair large data grp mem (Test.base α) μ.1 ?_
      enough.card enough.one enough.weight ?_
    · rw [Test.base_map, eq]
      exact Test.base_valid _ grp hμ
    · intro g
      rw [Test.base_map, Test.base_eval]
  · intro i
    obtain ⟨u, eu, er⟩ := clean_existsTest (cr i)
    exact pair large data grp mem u _
      (valid_bd (sep.valid i) eu)
      (by simpa using enough.dim i) (enough.degree i) (enough.weights i)
      (fun g => by rw [er]; rfl)
end

variable (setup : TameSetup X ρ G μ z)
include setup

/-- Criterion at a prime, to be applied with fixed N, D, r
and effective thresholds for the hypotheses. -/
theorem criterion
    (good : c.Good) (lift : c.IsLift μ μ') (iso : c.Isogeny (kbar p))
    {s : Signature} (r : s.Family n qbar)
    (sep : s.Separates (fun i => (r i).map (algebraMap qbar ℂ)) G (μ.base ℂ))
    {D} (enough : Enough G μ s D)
    (large : cost N D < p.val)
    (jet : JetOk X N (lengthNeeded N D) p)
    (hu : ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι)
    (cz : ∀ ι : qbar →+* Qpbar p, CleanGL ι z)
    (cm : ∀ ι : qbar →+* Qpbar p, CleanGL ι μ.2)
    (cm' : ∀ ι : qbar →+* Qpbar p, CleanGL ι μ'.2)
    (cr : ∀ (ι : qbar →+* Qpbar p) i, CleanTest ι (r i))
    (spread : ∀ ι : qbar →+* Qpbar p, s.Separates (fun i => reduceTest ι (r i)) G (μ.red p ι)) :
    HTLarge G μ ρ p ∧ Tame c μ' ρ p := by
  refine ⟨fun i => setup.hasHT (hu i) (cz i).fixed
    (fun g hg => Prod.ext rfl ((cm i).fixed g hg)), hu, fun i => (cm' i).int, ?_⟩
  intro j
  suffices ∃ ν, Below G p (tameLevel n) (localRedInertia ρ p j) (μ.red p j) ν by
    obtain ⟨ν, hν⟩ := this
    have red := lift.reduce_eval good (cm j).int (cm' j).int
    exact hν.lift iso _ (fun x => (red x).1) (fun x => (red x).2)
  rw [← inertiaRep_range (hu j), inertiaRep, redRep, MonoidHom.comp_assoc, inertiaGK]
  exact below_labelled large (setup.labelled jet U.jet (hu j) (clean_existsGL (cz j)))
    (setup.isGroup_bd p)
    (fun g => setup.rep.localRep_mem p ((resK K j).comp (Subgroup.inclusion (hu j)) g))
    setup.μ_mem_bd
    r sep enough (cm j) (cr j) (spread j)

end Tame

end OAI.NumberTheory.Transcendence.MumfordTate.J
