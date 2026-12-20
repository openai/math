module
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward
public import OAI.NumberTheory.ShaFiniteness.Jets.Track

/-!
## Recording a transfer and its inverse

Use a matrix over the ring of bounded regular functions on the
residue disk. It specializes to the transfer and is invertible
already over that ring by unit determinant at the center. Hence
both the matrix and its inverse admit records by locally integral
polynomials over K along a track.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical

variable {E : Geo} {p : Nat.Primes} {d j k : ℕ} [NeZero d]
  {K : Amb} [NumberField K] [IsGalois ℚ K]
  {u : Param} {A : Arena E u K}
  {e : ℂ ≃+* Cp p} {P : Pt}

lemma packet_budget (need : A.Need p) (e : ℂ ≃+* Cp p) {H : Packet E d j}
    (hd : Dyad d) (hj : Dyad j) (hb : A.Avoid H.b) (hs : A.Avoid (H.b + d • P)) :
    H.Budget (.fin e) P 1 :=
  ⟨(E.slack_good e need.good).le, by simp,
    by rw [hd.unit need.good e,one_mul],
    by rw [Packet.α,(hb.dyad (hj.mul hd)).rho need e,one_mul],
    by rw [hs.rho need e,one_mul]⟩

lemma det_bound {H : Packet E d j} (h : H.Budget (.fin e) P 1) :
    (World.fin e).v (H.center P).det ≤ 1 := by
  let M : Block d j (ball e) := Matrix.of fun x y => ⟨H.center P x y,show (World.fin e).v _ ≤ 1 by
    simpa using h.bound x y⟩
  have eq : (ball e).subtype M.det = (H.center P).det := (ball e).subtype.map_det M
  rw [← eq]
  exact M.det.property

namespace Fixture.Site

variable {F : Fixture A d} (need : A.Need p)
include need

lemma budget (hp : F.Site P) (e : ℂ ≃+* Cp p) (hj : Dyad j) :
    (F.packet hj).Budget (.fin e) P 1 :=
  packet_budget need e F.dyad hj F.avoid hp.avoids

lemma det_eq (hp : F.Site P) (e : ℂ ≃+* Cp p) (hj : Dyad j) :
    (World.fin e).v ((F.packet hj).center P).det = 1 := by
  have h := det_bound (hp.budget need e hj)
  have back : ((F.packet hj).slide (hp.safe hj)).Budget (.fin e) (-P) 1 := by
    apply packet_budget need e F.dyad hj hp.avoids
    simpa [packet] using F.avoid
  have eq := congrArg Matrix.det ((F.packet hj).slide_back (hp.safe hj))
  rw [Matrix.det_mul, Matrix.det_one] at eq
  mist only [h, det_bound back, congrArg (World.fin e).v eq]

variable {L : Dial E K e} (hc : F.Site L.center) (hj : Dyad j)
include hc hj

lemma clean (x y) : L.disk.Clean K ((F.packet hj).function x y) := by
  refine ⟨(F.based hj).function x y, ?_⟩
  apply (((hc.budget need e hj).function x y).mono (by simp)).restrict
  intro Q h
  simpa [Disk.mem_iff] using L.near h

def reservoir : Block d j (L.disk.algebra K) :=
  Matrix.of fun x y => ⟨_,hc.clean need hj x y⟩

lemma specialize (hm : P ∈ L.disk) {R : Type*} [CommRing R] [Algebra ℂ R] (a : Read E P R) :
    (Disk.read hm a).mapMatrix (hc.reservoir need hj) = (F.packet hj).transfer a := by
  have b := (hc.budget need e hj).near (Q := P) (by simpa using L.near hm)
  ext x y
  rw [(F.packet hj).transfer_eq b.clear]
  rfl

lemma unimodular : IsUnit (hc.reservoir need hj) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply L.unit
  change (World.fin e).v (Disk.read L.mem (Read.here E L.center) _) = 1
  rw [RingHom.map_det, hc.specialize]
  exact hc.det_eq need e hj

variable {I : Type*} [Finite I] {z : I → Pt} {Y : I → Polynomial ℂ}
    {a : I → Option (Arc E K)} (t : L.Track z Y a)
include t

lemma record (k : ℕ) (x y) :
    Record K e Y (fun i => F.spray (z i) (a i) hj k x y) := by
  simp only [spray, ← fun i => hc.specialize need hj (t.mem i) (along (z i) (a i) k)]
  exact t.record (hc.clean need hj x y) k

lemma record_inv (k : ℕ) (x y) :
    Record K e Y (fun i => Ring.inverse (F.spray (z i) (a i) hj k) x y) := by
  simp only [spray, ← fun i => hc.specialize need hj (t.mem i) (along (z i) (a i) k),
    ← map_inverse _ (hc.unimodular need hj)]
  exact t.record ((Ring.inverse (hc.reservoir need hj) x y).property) k

end Fixture.Site

section

variable {B : Type*} [Field B] {ι : Type*}

def LocalMat (v : FinEmb B p) (M : Matrix ι ι B) : Prop := ∀ x y, ‖v (M x y)‖ ≤ 1

def LocalBoth [Fintype ι] [DecidableEq ι] (v : FinEmb B p) (M : Matrix ι ι B) : Prop :=
  LocalMat v M ∧ LocalMat v (Ring.inverse M)

end

/-- Every K-element integral at `e` is integral at `v`. -/
def SameBall (e : ℂ ≃+* Cp p) (v : FinEmb K p) : Prop :=
  ∀ x : K, (x : ℂ) ∈ slice K e → ‖v x‖ ≤ 1

variable {v : FinEmb K p}

omit [NumberField K] [IsGalois ℚ K] in
lemma sameBall_of_ext (h : ∀ x : K, e x = v x) : SameBall e v :=
  fun _ hx => by rw [← h]; exact hx.2

omit [NumberField K] [IsGalois ℚ K] in
lemma Copy.lokal {ι : Type*} {M : Matrix ι ι K} {B : Matrix ι ι ℂ}
    (h : Copy M B) (hv : SameBall e v) (hb : ∀ x y, B x y ∈ slice K e) :
    LocalMat v M := fun x y => hv _ (by rw [h x y]; exact hb x y)

namespace Fixture

def LocalPath (F : Fixture A d) (v : FinEmb K p) (P : Pt) (a : Option (Arc E K)) : Prop :=
  ∀ j, Dyad j → ∀ k, LocalBoth v (F.forward P a j k)

namespace Site

variable {F : Fixture A d} (need : A.Need p)
include need

lemma localPath {L : Dial E K e} (hc : F.Site L.center)
    {I : Type*} [Finite I] {z : I → Pt} {Y : I → Polynomial ℂ}
    {a : I → Option (Arc E K)} (t : L.Track z Y a)
    (hv : SameBall e v) (i : I) (hi : F.Site (z i)) :
    F.LocalPath v (z i) (a i) := by
  intro j hj k
  exact ⟨(hi.forward_copy _ hj k).lokal hv
      (flat_mem (fun x y => (hc.record need hj t k x y).eval (t.node i))),
    (hi.forward_inv _ hj k).lokal hv
      (flat_mem (fun x y => (hc.record_inv need hj t k x y).eval (t.node i)))⟩

lemma local_none (hp : F.Site P) (v : FinEmb K p) : F.LocalPath v P none := by
  obtain ⟨e,he⟩ := extendFinite v
  let L := dial A e need hp.point
  exact localPath need hp (L.still (z := fun _ : Unit => P) (Y := fun _ => 0)
      (fun _ => rfl) L.mem hp.point (fun _ => zero_mem _)) (sameBall_of_ext he) () hp

end Site

end Fixture

end OAI.NumberTheory.ShaFiniteness.Jets
