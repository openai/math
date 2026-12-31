module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.String.Mood
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Diagonal
public import OAI.NumberTheory.Langlands.LatticeModifications.PathDegree

/-!
# Mood: endpoint multidegree and its normalization by marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG _root_.OAI.NumberTheory.Langlands.Witt

section
variable {n p : ℕ} [Fact p.Prime] {E : Type}
    {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]

namespace ADLV

lemma bound_iff (g : Gauge n E (Laurent p R)) (m) :
    g.Bounded m ↔ ∀ e, Bound m (g e) :=
  forall_and.symm

lemma Size.degree_lower [IsDomain R] {g : GroupMat n p R} {m}
    (h : Size m g.val) : -(n*m) ≤ degree g := by
  let d := diag p R (fun _ : Fin n => m)
  have hd : Size (-m) d.val := size_diag.mpr (by simp)
  have h' := h.mul hd
  rw [add_neg_cancel] at h'
  have : 0 ≤ degree (g * d) := Size.degree_nonneg h'
  rw [degree_mul, degree_diag] at this
  simpa [total] using neg_le_iff_add_nonneg.mpr this

lemma Bound.degree_bound [IsDomain R] {g : GroupMat n p R} {m}
    (h : Bound m g) : |degree g| ≤ n*m :=
  abs_le.mpr ⟨h.1.degree_lower, by simpa using h.2.degree_lower⟩

lemma frob_one : frob (p := p) (R := R) 1 = Laurent.frob.toRingHom := by
  rw [frob,pow_one]

lemma F_eq (σ : Equiv.Perm E) (g : Gauge n E (Laurent p R)) (e : E) :
    Gauge.F σ g e = gmap (frob 1) (g (σ.symm e)) := by
  rw [frob_one]
  rfl

end ADLV

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    {P : Profile n E}

lemma Coset.Bounded.degree_bound {x : Coset n E (WittVector p (unitBall K)) (Frame p K)} {m}
    (hx : x.Bounded m) (e) : |x.red.degreeAt e| ≤ n*m := by
  cases x
  rw [bounded_mk] at hx
  exact ((ADLV.bound_iff ..).mp hx e).degree_bound

namespace Tags

variable (σ : Equiv.Perm E) (z : P.Panel → Tag p K)

lemma red_F (g) : Gauge.map (Frame.red p K) ((ofTag P σ z).F g) =
    Gauge.F σ (Gauge.map (Frame.red p K) g) := by
  funext e
  exact Units.ext (Matrix.ext fun i j => Frame.red_frob ((g _).val i j))

lemma degree_twist (x) (e) : ((ofTag P σ z).twist x).red.degreeAt e =
    x.red.degreeAt (σ.symm e) := by
  cases x
  rw [twist_mk,Coset.red_mk,red_F,Coset.degreeAt_mk, ADLV.F_eq]
  exact ADLV.degree_frob ..

namespace String
variable {σ z}

lemma degree_offset (x y : (ofTag P σ z).String) (v : P.Vertex) (e : E) :
    (x.lat v).red.degreeAt e - (y.lat v).red.degreeAt e =
    x.mood (σ.symm e) - y.mood (σ.symm e) := by
  induction v using Fin.induction with
  | zero =>
    rw [x.start,y.start,degree_twist,degree_twist]
  | succ i ih =>
    rw [Step.Modifies.shift_degreeAt (t := z (.inl i)) (x.leg i),
        Step.Modifies.shift_degreeAt (t := z (.inl i)) (y.leg i),add_sub_add_right_eq_sub]
    exact ih

lemma mood_eq (x y : (ofTag P σ z).String) (v : P.Vertex) :
    x.mood = y.mood ↔ (x.lat v).red.degreeAt = (y.lat v).red.degreeAt := by
  constructor
  · exact fun h => funext fun e => sub_eq_zero.mp (by rw [degree_offset,h,sub_self])
  · intro h
    funext e
    obtain ⟨e,rfl⟩ := σ.symm.surjective e
    exact sub_eq_zero.mp (by rw [← degree_offset x y v,h,sub_self])

lemma bounded_of_lat (x : (ofTag P σ z).String) (v : P.Vertex) {m}
    (h : (x.lat v).Bounded m) : x.Bounded (m + P.word.length) := by
  have h' (w : P.Vertex) (hw : v ≤ w) : (x.lat w).Bounded (m + w.val) := by
    induction w using Fin.induction with
    | zero =>
      have : v = 0 := le_antisymm hw (Fin.zero_le _)
      simpa [this] using h
    | succ i ih =>
      rcases hw.eq_or_lt with rfl|hw
      · exact h.weaken (by omega)
      · exact (Step.Modifies.bounded (t := z (.inl i)) (x.leg i) (ih (Nat.lt_succ_iff.mp hw))).weaken
          (by simp [add_assoc])
  exact h' _ (Fin.le_last _)

end String
end Tags
end

namespace FieldSetup.Scope.Rig

open ArithmeticGeometry.Langlands

open Tags.String MGL Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {d : AutoSpace S.n F} {x y : a.String z}
    {k : ℕ} {C s t : ℝ}

lemma Around.mood (h : Around t x y) : x.mood = y.mood := by
  obtain ⟨_,hp,_,hh⟩ := h
  unfold Tags.String.mood
  rw [(hh.lat _).red hp]

@[simp] lemma mood_cm (a : l.Rig) (N z) : (a.cm N z).mood = 0 := by
  funext e
  rw [Tags.String.mood, cm_last,Coset.degreeAt_mk]
  exact Residual.degree_one

lemma mood_inv (x : a.String z) (e : S.Emb) : x.mood e = x.mood (l.perm.symm e) := by
  have h : x.mood e - (a.cm 1 z).mood e =
      x.mood (l.perm.symm e) - (a.cm 1 z).mood (l.perm.symm e) :=
    degree_offset x _ (Fin.last _) e
  simpa only [mood_cm, Pi.zero_apply,sub_zero] using h

lemma red_gauge (j : l.J) :
    Gauge.map (Frame.red p _) (l.field.gauge j) = J.gauge j := by
  ext e i k
  let x := (J.gauge j e).val i k
  refine (Frame.red_of (Laurent.map (CpUnram.resLift p) x)).trans ?_
  have h : (unitBall.residue _).comp (CpUnram.resLift p) = RingHom.id _ :=
    RingHom.ext fun _ => CpUnram.residue_resLift ..
  rw [← RingHom.comp_apply, ← Laurent.map_comp,h,Laurent.map_id]
  rfl

def semitone (j : l.J) (e : S.Emb) : ℤ := Residual.degree (J.gauge j e)

lemma semitone_mul (j i : l.J) :
    semitone (j*i) = semitone j + semitone i := by
  funext
  unfold semitone
  rw [map_mul]
  exact Residual.degree_mul ..

lemma semitone_inv (j : l.J) : semitone j⁻¹ = - semitone j := by
  funext
  unfold semitone
  rw [map_inv]
  exact ADLV.degree_inv _

lemma mood_shift (x : a.String z) (j : l.J) :
    ((a.cue z).shift j x).mood = semitone j + x.mood := by
  funext e
  rw [Pi.add_apply]
  unfold Tags.String.mood
  rw [Quake.shift_lat]
  cases x.lat (Fin.last _) with |mk g =>
  change Residual.degree (Gauge.map (Frame.red p _) (l.field.gauge j * g) e) = _
  rw [map_mul, red_gauge]
  exact Residual.degree_mul ..

lemma semitone_surj (u : S.Emb → ℤ) (h : ∀ e, u e = u (l.perm.symm e)) :
    ∃ j : l.J, semitone j = u := by
  let v (x : ℤ) : Fin S.n → ℤ := fun i => if i=0 then x else 0
  refine ⟨J.mk (fun e => ADLV.diag _ _ (v (u e))) ?_, ?_⟩
  · funext e
    change Gauge.F l.perm (fun e => ADLV.diag _ _ (v (u e))) e = _
    rw [ADLV.F_eq, ADLV.map_diag,← h]
  · funext e
    rw [semitone,J.gauge_mk]
    exact (ADLV.degree_diag _).trans (by simp [ADLV.total,v])

lemma semitone_cover (a : l.Rig) (k : ℕ) :
    ∃ K : Set l.J, K.Finite ∧ ∀ {z} (x : a.String z), x.Bounded k →
      ∃ j ∈ K, ((a.cue z).shift j⁻¹ x).mood = 0 := by
  let b : ℤ := S.n*k
  let U := {u : S.Emb → ℤ | (∀ e, u e = u (l.perm.symm e)) ∧ ∀ e, |u e| ≤ b}
  have finite : U.Finite :=
    (Finite.pi' (fun _ => finite_Icc (-b) b)).subset fun _ hu e => abs_le.mp (hu.2 e)
  let := finite.fintype
  choose j hj using fun u : U => semitone_surj _ u.2.1
  refine ⟨_,finite_range j, fun x hx => ?_⟩
  let u : U := ⟨x.mood,mood_inv x,Coset.Bounded.degree_bound hx⟩
  exact ⟨_,mem_range_self u,by rw [mood_shift,semitone_inv,hj]; exact neg_add_cancel _⟩

/-- Bass law at one tier. -/
def Traced (u : a.U z) (k : ℕ) : Prop :=
  ∀ d ∈ levels S k, ∀ x y : a.String z, x.Bounded k → y.Bounded k →
    x.mood = y.mood → bass u d x = bass u d y

lemma Traced.weaken (h : Traced u k) {m} (hle : m ≤ k) : Traced u m :=
  fun d hd x y hx hy => h d ((levels S).subset hle hd) x y
    (hx.weaken (by exact_mod_cast hle)) (hy.weaken (by exact_mod_cast hle))

lemma BassLaw.traced {E} (h : a.BassLaw E) (hC : 0 ≤ C) (hu : Tested u (E k) C) :
    Traced u k := h hC k u hu

lemma Traced.center (h : Traced u k) (hd : d ∈ levels S k)
    (hx : x.Bounded k) (hm : x.mood = 0) :
    bass u d (a.center z) = bass u d x :=
  h _ hd _ _ ((a.cm_bound ..).weaken (Int.natCast_nonneg k)) hx ((mood_cm ..).trans hm.symm)

lemma exists_relabel [HaveLocale] (a : l.Rig) (k : ℕ) :
    ∃ n ≥ k, ∀ {z C} (u : a.U z), Traced u n → Tested u n C →
      ∀ d ∈ levels S k, ∀ x : a.String z, x.Bounded k → ∃ e, Relabel u d x n e := by
  obtain ⟨K,hK,h⟩ := semitone_cover a k
  obtain ⟨i,hi⟩ := tier_mark k hK.isCompact
  obtain ⟨j,hj⟩ := tier_shift l k (hK.image Inv.inv).isCompact
  let n := max k (max i j)
  refine ⟨n,le_max_left ..,fun u ht hu d hd x hx => ?_⟩
  obtain ⟨g,hg,hm⟩ := h x hx
  have he := (levels S).subset (show i ≤ n by omega) (hi d hd g hg)
  exact ⟨_,he,⟨g,rfl⟩,(hu.weaken (le_max_left ..)).bass_le_self hd hx,
    (ht.center he ((hj _ (mem_image_of_mem _ hg) hx).weaken (by omega)) hm).trans
      (hu.shift_bass ..)⟩
