module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# First-order wall coordinates of neighboring actual frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene Profile Gauge Step
open scoped Matrix

section
variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {s : Step n E} {I : Ideal R} {t a : A} {z : Rˣ}

private lemma reads_kick (hz : algebraMap A R t = z.val)
    {x : Gauge n E R} {K : Gauge n E A} {M : MatFamily n E A} {v : s.UpperIdx → A}
    (m : matrix K = 1 + a • M)
    (k : Coset.Close I
      (Coset.mk A (x * Gauge.map (algebraMap A R) (s.upper (a • v)) * s.diag z))
      (Coset.mk A (x * Gauge.map (algebraMap A R) K * s.diag z)))
    (J : Ideal A) (hJ : I.comap (algebraMap A R) ≤ J) (ht : t ∈ J)
    (ha : a * a ∈ J) (i : s.UpperIdx) :
    a * (v i - s.rimPart M i) ∈ J := by
  obtain ⟨e,he⟩ := exists_edge (g := (s.upper (a • v))⁻¹ * K)
    hz (by rw [map_mul,map_inv,mul_assoc,_root_.mul_inv_cancel_left]) k J hJ ht
  have h := e.rim_zero i.1.prop i.2.prop
  rw [he,matrix_map,MatFamily.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Ideal.Quotient.eq_zero_iff_mem] at h
  change s.rimPart _ i ∈ J at h
  rw [map_mul,← s.upper_neg,matrix_upper,off_negate,off_scale,m] at h
  simp only [add_mul,mul_add,neg_mul,one_mul,mul_one] at h
  simp only [smul_mul_assoc, mul_smul_comm,smul_smul,rimPart_add,rimPart_neg,
    rimPart_one,rimPart_scale,rimPart_off,zero_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at h
  have h' := J.mul_mem_right (s.rimPart (s.off v * M) i) ha
  rw [mul_sub]
  convert neg_mem (add_mem h h') using 1
  abel

end

section

open Tags

variable {n : ℕ} {E : Type} {P : Profile n E}
    {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p]
    {π : E ≃ E} {t : P.Panel → Tag p K}
    {d : P.BoxIdx → ℝ} {a : P.Panel → unitBall K} {L : ℝ}
    {x y : (ofTag P π t).Framed} {i : P.Panel}
    {v : P.SliceIdx → WittVector p (unitBall K)}
    {u : Gauge (P.size i) (P.Factors i) (WittVector p (unitBall K))}
    {M : MatFamily (P.size i) (P.Factors i) (WittVector p (unitBall K))}

private lemma kick_dial (f : Dial t d a L) (h : (ofTag P π t).DepthOK (depth p K) p)
    (r : Framed.Box (depth p K) d x y)
    (m : matrix u = 1 + WittVector.teichmuller p (a i) • M)
    (k : y.data.before i = x.data.before i * u)
    (e : (x.turn a v).string = y.string) (j : (P.step i).UpperIdx) :
    ‖WittVector.constantCoeff (v ⟨i,j⟩) -
      WittVector.constantCoeff ((P.step i).rimPart M j)‖ ≤ Real.exp (-L) := by
  have c := f.feels_turn h x v i le_rfl
  rw [e,Framed.Feels,y.post_lead] at c
  have prev : Framed.Under (depth p K) d (depth p K (d (P.outIdx i) + L)) i := by
    cases i with
    | inl i => exact h.anti (f.prev i)
    | inr => trivial
  have r' : Congr (depth p K (d (P.outIdx i) + L)) (y.lead i)
      (x.lead i * Gauge.map (algebraMap _ _) u) := by
    rw [Framed.lead,k,map_mul,Framed.lead,mul_assoc]
    exact (r.prev h f.native prev).symm.mul (.refl ..)
  have b := c.trans (Coset.close_mk_of_congr (r'.mul (.refl ..)))
  rw [← map_sub, ← Contact.short_tag (f.tag i), ← Contact.tag_shift (f.norm i) f.pos.le]
  refine reads_kick (v := fun j => v ⟨i,j⟩) ((ofTag P π t).z_val i).symm m b _ ?_ ?_ ?_ j
  · rw [comap_depth]; exact le_sup_left
  · rw [ofTag_tag]
    exact (show Ideal.span {(t i).α} ≤ _ from le_sup_right) (Ideal.subset_span rfl)
  · rw [Contact.tag_shift (f.norm i) f.pos.le]
    exact (show integralDepth p K L ≤ _ from le_sup_left)
      (Contact.shallower (f.margin i) (Contact.depth_teich.mpr (f.norm i).le))

end

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {f : Fan S} {e : Season f F}
variable {T : Trait S} {N : Precision S}

abbrev edge (i : S.Panel) := (S.profile i.1).step i.2
abbrev EMatrix (i : S.Panel) :=
  MatFamily ((S.profile i.1).size i.2) ((S.profile i.1).Factors i.2)
abbrev EGauge (i : S.Panel) (A : Type) [CommRing A] :=
  Gauge ((S.profile i.1).size i.2) ((S.profile i.1).Factors i.2) A

def peg (i : S.Panel) (j : (edge i).UpperIdx) : S.Rung := toRung ⟨i.1,i.2,j⟩

lemma each_peg (r : S.Rung) : ∃ i j, peg i j = r := by
  obtain ⟨⟨i,j,k⟩,rfl⟩ := bijective_toRung.2 r
  exact ⟨⟨i,j⟩,k,rfl⟩

def row {A : Type} (z : S.Rung → A) (i : S.Panel) := z ∘ peg i

@[simp] lemma panel_peg (i : S.Panel) (j) : panel (peg i j) = i := panel_rung _

@[simp] lemma weight_peg (i : S.Panel) (j) : weight f (peg i j) = f.b i := by simp [weight]

abbrev tooth (e : Season f F) (i : S.Panel) := e.factor i.1 i.2

@[simp] lemma tick_peg (i : S.Panel) (j) : tick e (peg i j) = tooth e i := by
  rw [tick,panel_peg]

abbrev socket {A : Type} [CommRing A] (a : S.Changes A) (i : S.Panel) : EGauge i A :=
  ((a i.1).1 i.2).1

variable (h : e.Active T N)
include h

lemma vec_kick (x : Cradle e) {y : e.C.Framed} (hy : x.second.strings = y.strings)
    (r : Tune.Near (gate e) (Tune.ofFramed x.x) (Tune.ofFramed y))
    {i : S.Panel} {M : EMatrix i F.W} {u : EGauge i F.W}
    (m : matrix u = 1 + WittVector.teichmuller R.p (tooth e i) • M)
    (k : (y i.1).data.before i.2 = (x.x i.1).data.before i.2 * u)
    (j : (edge i).UpperIdx) :
    ‖row x.vec i j - WittVector.constantCoeff ((edge i).rimPart M j)‖ ≤ ‖e.t‖ := by
  rw [h.exp]
  rw [Cradle.second,sat_turn] at hy
  exact kick_dial (v := fun t => x.q (toRung ⟨i.1,t⟩)) (h.dial _)
    (Tags.witt_depthOK ..) (r.box i.1) m k (congrFun hy i.1) j

lemma vec_transfer {x y : Cradle e} {a : S.Changes F.W} (k : Transfer x.x y.x a)
    (hy : x.second.strings = y.second.strings)
    (i : S.Panel) (j) :
    e.t ∣ row y.vec i j - ((edge i).rim
      (Gauge.map WittVector.constantCoeff (socket a i)) *ᵥ row x.vec i) j := by
  let p := Ideal.Quotient.mk (Ideal.span {e.t})
  let d := h.dial i.1
  have rez (z : Cradle e) := d.feels_turn (Tags.witt_depthOK ..) (z.x i.1)
    (fun j => z.q (toRung ⟨i.1,j⟩)) i.2 le_rfl
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  rw [RingHom.map_mulVec,map_rim]
  refine congrFun ((rez x).transfer_short (g := socket a i) (rez y) (d.norm _) d.pos.le
    (d.margin _) (d.tag _) ?_ ?_ ?_ (p.comp WittVector.constantCoeff) ?_) j
  · rw [socket,k.src]
    change Congr _ ((y.x i.1).tail i.2 * _) _
    rw [_root_.mul_inv_cancel_left]
    exact .refl ..
  · convert Coset.Close.refl _ _ using 1
    exact congrArg (fun s => Tags.String.post s i.2) (k.string i.1).symm
  · rw [Cradle.second,sat_turn,Cradle.second,sat_turn] at hy
    convert Coset.Close.refl _ _ using 1
    exact congrArg (fun s : e.C.Strings => (s i.1).post i.2) hy.symm
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (ball_dvd (hb.trans h.exp.ge)))

lemma vec_same {x y : Cradle e} (ex : x.x = y.x)
    (hy : x.second.strings = y.second.strings) (r) :
    ‖y.vec r - x.vec r‖ ≤ ‖e.t‖ := by
  have k : Transfer x.x y.x 1 := by rw [ex]; exact .one _
  obtain ⟨i,j,rfl⟩ := each_peg r
  have b := vec_transfer h k hy i j
  rw [show socket _ _ = 1 from rfl,map_one,rim_one,Matrix.one_mulVec] at b
  obtain ⟨c,hc⟩ := b
  change ‖row y.vec _ _ - row x.vec i j‖ ≤ _
  rw [hc,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) c.2

/-- With positive-clearance vector coordinates a new cable representing
the same site may be taken uniformly small in all digits. -/
lemma recenter (hc : BoxReady e.C) (x : Cradle e) {s : ℝ}
    (hs : 0 < s) (hl : s ≤ e.L) (hv : ∀ r, ‖x.vec r‖ ≤ Real.exp (-s)) :
    ∃ q : Cable S F, (sat e x.x q).strings = x.second.strings ∧
      (∀ r, q r ∈ F.osc.bracket s) ∧ (∀ r, ‖zeroeth q r - x.vec r‖ ≤ ‖e.t‖) := by
  let d : S.Depths := fun i j => gate e i j + s
  have hd : d.Native := by
    intro i
    have m := gate_native h i
    refine ⟨fun j => add_pos (m.pos _) hs, fun j => add_le_add (m.leg j) le_rfl, ?_⟩
    unfold d
    rw [mul_add]
    exact add_le_add m.cut (le_mul_of_one_le_left hs.le
      (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le))
  have le : gate e ≤ d := fun _ _ => le_add_of_nonneg_right hs.le
  have hx : e.C.Near d x.x.strings x.second.strings := by
    rw [Cradle.second,sat_turn]
    intro i
    apply ((h.dial i).short (Tags.witt_depthOK ..) (x.x i) _ (hd i)
      (le i) (fun _ => add_le_add le_rfl hl)).mpr
    simpa only [d,gate,add_sub_cancel_left] using! fun j => hv (toRung ⟨i,j⟩)
  obtain ⟨z,hz,m⟩ := exists_ply hc hd x.x hx
  choose q hq using fun r => Contact.teich_dvd (norm_tick h r) (hz.mono le r)
  obtain rfl : z = scale e q := funext hq
  refine ⟨q,m,fun r => (Contact.teich_mul_depth (norm_tick h r)).mp (hz r),
    vec_same h (y := ⟨x.x,q⟩) rfl m.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
