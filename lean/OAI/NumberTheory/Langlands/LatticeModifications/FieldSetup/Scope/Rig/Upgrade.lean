module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Fade
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Bends
public import OAI.NumberTheory.Langlands.LatticeModifications.Mood

/-!
# Upgrading to torus stencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open MGL Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {k : ℕ} {e : AutoSpace S.n F} {C : ℝ}

private lemma unit_pitch {j : l.J} (hj : j ∈ J.unit _ _ _ _) : semitone j = 0 := by
  obtain ⟨x,h⟩ := hj
  funext e
  rw [semitone,← h]
  exact Residual.degree_of (x e)

private structure Wing (a : l.Rig) (k n : ℕ) : Prop where
  le : k ≤ n
  label {e : _} (he : e ∈ levels S k) {j : l.J} (hj : j ∈ J.unit _ _ _ _) :
    mark e j ∈ levels S n
  bound {j : l.J} (hj : j ∈ J.unit _ _ _ _) (N z : _) :
    ((a.cue z).shift j (a.cm N z)).Bounded n

variable [HaveLocale]

private lemma wing_exists (a : l.Rig) (k) : ∃ n, Wing a k n := by
  let K : Subgroup l.J := J.unit _ _ _ _
  have hc : IsCompact (K : Set l.J) := J.Valid.co.isCompact
  obtain ⟨v,lbl⟩ := tier_mark k hc
  obtain ⟨w,bnd⟩ := tier_shift l 0 hc
  refine ⟨k+v+w,by omega, fun he _ hj => ?_, fun hj N z => ?_⟩
  · exact (levels S).subset (by omega : v ≤ k+v+w) (lbl _ he _ hj)
  · have hx : (a.cm N z).Bounded (0 : ℕ) := by simpa using a.cm_bound N z
    exact (bnd _ hj hx).weaken (by exact_mod_cast (show w ≤ k+v+w by omega))

variable {d : AutoSpace S.n F} {x : a.String z} {n : ℕ}

omit [HaveLocale] in
private lemma Wing.same (w : Wing a k n) (hu : Tested u n C) (tr : Traced u n)
    (he : Relabel u d x k e) (N) {j : l.J} (hj : j ∈ J.unit _ _ _ _) :
    bass u (mark e j) (a.cm N z) = bass u d x := by
  have eq := hu.shift_bass e ((a.cue z).shift j (a.cm N z)) j
  rw [← Quake.shift_mul,inv_mul_cancel,Quake.shift_one] at eq
  rw [eq, ← tr.center (he.weaken w.le).tier (w.bound hj _ _) ?_,he.bass_eq]
  rw [mood_shift,mood_cm,unit_pitch hj,add_zero]

open Tori

private lemma Wing.step (w : Wing a k n) (hu : Tested u n C) (tr : Traced u n)
    {L t T ε price : ℝ} (low : Low u d x k (a.center z) 1 L) (ht : 0 < t) (hT : t ≤ T)
    (hp : ε < price) (B : Set (Stave S.aux ℤ))
    (pick : ∀ g : a.Stage, g.z = z → g.Small L →
      ∃ e ∈ g.labels, ∃ N ∈ B, ∃ v, Synch t (a.cm N g.z) v ∧ g.u e v ≤ g.floor + ε*t) :
    ∃ N ∈ B, Low u d x n (a.cm N z) T price := by
  obtain ⟨e,he,low⟩ := low
  let K : Subgroup l.J := J.unit _ _ _ _
  let g : a.Stage := {
    z := z, u := u, k := n, C := C, tests := hu, floor := bass u d x
    labels := mark e '' (K : Set l.J)
    ne := ⟨_,1,one_mem K,rfl⟩
    tier := by
      rintro _ ⟨_,hj,rfl⟩
      exact w.label he.tier hj
    stable := by
      rintro _ ⟨j,hj,rfl⟩ i hi
      exact ⟨_,K.mul_mem hj hi,mark_mul e j i⟩
    same := by
      rintro _ ⟨_,hj,rfl⟩ b
      exact w.same hu tr he _ hj
  }
  have start : g.Small L := by
    obtain ⟨v,hv,cost⟩ := low 1 le_rfl _ (.refl _)
    rw [mul_one] at cost
    exact ⟨e,⟨1,one_mem K,mark_one e⟩,v,hv,cost⟩
  obtain ⟨_,⟨j,hj,rfl⟩,N,hN,v,hv,cost⟩ := pick g rfl start
  have eq := w.same hu tr he N hj
  have rel : Relabel u d x n (mark e j) :=
    ⟨w.label he.tier hj,Via.move he.via j,he.bass_le,w.same hu tr he _ hj⟩
  refine ⟨N,hN,rel.low_of_slope hu (inChart_cm ..) eq.le ht ?_ hp hT⟩
  rw [eq]
  exact le_trans (hu.cap_le rel.tier ((inChart_cm ..).bound _) ((around_iff ht).mpr hv)) cost

theorem full_of_chromatic (hs : S.Strong p) (a : l.Rig)
    (plays : ∀ c : a.Chroma, c.PlaysBars)
    {E} (inc : ∀ k, k ≤ E k) (h : a.North E) :
    ∃ E, (∀ k, k ≤ E k) ∧ a.Full E := by
  choose n wn using fun k => wing_exists a (E k)
  have en : E ≤ E ∘ n := fun k => (wn k).le.trans (inc _)
  have h' := h.weaken en
  refine ⟨E ∘ n,fun k => (inc k).trans (en k),?_⟩
  refine {
    anchor := fun hC => h'.anchor hC
    test := fun hC hp r hr => h'.test hC hp r hr
    bassLaw := h'.bassLaw
    torus := ?_
  }
  intro C price hC hp z₀ β lit
  obtain ⟨τ,hτ,rfl,eq⟩ := lit.full
  let c : a.Chroma := ⟨z₀,Tag.standard p τ hτ,τ,lit,eq,rfl,hs⟩
  obtain ⟨L,_,anchor⟩ := h.anchor hC
  obtain ⟨t,ht,T,hT,fade⟩ := Chroma.fade (plays c) L (half_pos hp)
  have pos := (interval_pos p).trans_le ht
  obtain ⟨B,fin,net⟩ := c.bend_net t
  refine ⟨T,pos.trans_le hT,a.bent '' B, fin.image _, ⟨(fin.image _).image _, ?_, ?_⟩⟩
  · rintro z hz _ ⟨_,⟨b,_,rfl⟩,rfl⟩
    exact c.bent_shallow b (TagSynch.mono hz (ht.trans hT))
  · intro z hz k u hu d hd x hx
    change Tested u (E (n k)) C at hu
    have low := anchor k u (hu.weaken (en k)) d hd x hx 1 zero_lt_one
    have tr := BassLaw.traced h.bassLaw hC hu
    obtain ⟨N,hN,low⟩ := (wn k).step (hu.weaken (inc _)) tr low pos hT
      (half_lt_self hp) (a.bent '' B) (by
        intro g eg small
        have zg : TagSynch T g.z c.z := eg.symm ▸ hz
        obtain ⟨e,he,b,v,hv,hc⟩ := fade g zg small
        obtain ⟨b',hb',b'b⟩ := net b
        exact ⟨e,he,_,⟨_,hb',rfl⟩,v,(b'b _ (zg.mono hT)).trans hv,hc⟩)
    exact ⟨a.toric N,⟨N,hN,rfl⟩,low.weaken (inc _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
