module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Capacity

/-!
# The turn profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

variable (a) in
/-- Environment for taking the profile, with labels closed under unit marking. -/
structure Stage where
  z : S.Timbre p
  u : a.U z
  k : ℕ
  C : ℝ
  tests : Tested u k C
  labels : Set (AutoSpace S.n F)
  ne : labels.Nonempty
  tier : labels ⊆ levels S k
  stable {e} (he : e ∈ labels) {j : l.J} :
    j ∈ J.unit _ _ _ _ → mark e j ∈ labels
  floor : ℝ
  same {e} (he : e ∈ labels) (b : a.Bend) : bass u e (a.cm (a.bent b) z) = floor

namespace Stage

variable (g : a.Stage)

def raw (e : AutoSpace S.n F) (b : a.Bend) (x : a.Key → WI p) : ℝ := g.u e (a.color g.z b x)

def score (d : a.Tuple) : ℝ :=
  sInf {v | ∃ e ∈ g.labels, ∃ b x, c.In d x ∧ v = g.raw e b x - g.floor}

variable {e : AutoSpace S.n F} {x : a.Key → WI p} {d : a.Tuple}

lemma raw_ge (he : e ∈ g.labels) (b) (hx : a.Soft x) :
    g.floor ≤ g.raw e b x := by
  rw [← g.same he b]
  obtain ⟨_,ht,h⟩ := hx.paint.synch_cm g.z (a.bent b)
  exact g.tests.bass_le (g.tier he) ((inChart_cm ..).bound _) ⟨_,ht,le_rfl,h⟩

variable {c}

lemma paid (hd : Pos d) (he : e ∈ g.labels) (b) (hx : c.In d x) :
    g.score c d + g.floor ≤ g.raw e b x := by
  rw [← le_sub_iff_add_le,score]
  refine csInf_le ?_ ⟨_,he,b,x,hx,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨_,he,_,_,hx,rfl⟩
  exact sub_nonneg.mpr (g.raw_ge he _ (hx.soft hd))

lemma bound {v : ℝ}
    (h : ∀ e ∈ g.labels, ∀ b x, c.In d x → v + g.floor ≤ g.raw e b x) :
    v ≤ g.score c d := by
  rw [score]
  obtain ⟨_,he⟩ := g.ne
  refine le_csInf ⟨_,_,he,0,0,c.in_zero _,rfl⟩ ?_
  rintro _ ⟨_,he,_,_,hx,rfl⟩
  exact le_sub_iff_add_le.mpr (h _ he _ _ hx)

lemma pick {v} (h : g.score c d < v) :
    ∃ e ∈ g.labels, ∃ b x, c.In d x ∧ g.raw e b x < v + g.floor := by
  by_contra! bad; exact h.not_ge (g.bound bad)

variable (c)

lemma score_nonneg (hd : Pos d) : 0 ≤ g.score c d :=
  g.bound (fun _ he b _ hx => by rw [zero_add]; exact g.raw_ge he b (hx.soft hd))

lemma mono {d' : a.Tuple} (hd : Pos d) (hle : ∀ j, d (some j) ≤ d' (some j)) :
    g.score c d ≤ g.score c d' :=
  g.bound fun _ he b _ hx => g.paid hd he b (hx.down hle)

lemma flat {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    g.score c (box t s) ≤ g.score c (box s s) :=
  g.mono c (by rintro (_|_); exact ht; exact hs) (fun _ => le_rfl)

lemma voice_back (X : Sheet p) (s : X.Pt) :
    (voice l X s).w.comp (Band l X).incl.w = RingHom.id (WI p) :=
  RingHom.ext fun _ => Osc.Hom.w_back _ _

lemma raw_majorant (he : e ∈ g.labels) (b) {X : Sheet p} {r}
    (h : a.SoftAt (Band l X) r) (s : X.Pt) :
    Majorant X (fun t => g.raw e b ((voice l X t).w ∘ r)) s 0 := by
  have hs : a.SoftAt (Band l X) (a.tinct (Band l X).incl.w r) := by
    obtain ⟨_,hp,hr⟩ := h
    exact ⟨_,hp,tinct_mem _ hr⟩
  have back (t : X.Pt) :
      (voice l X t).w ∘ a.tinct (Band l X).incl.w r =
        a.paint ((voice l X t).w ∘ r) := by
    rw [map_tinct,voice_back]
  simpa only [back, raw,color] using g.tests.arpeggio hs (g.tier he) (a.bent b) s

private lemma glide {u v : a.Tuple} (hu : Pos u) (hv : Pos v)
    {θ} (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    (h : ∀ i, (1-θ)*u i + θ*v i < d i) :
    (1-θ)*g.score c u + θ*g.score c v ≤ g.score c d := by
  apply g.bound
  intro e he b x hx
  obtain ⟨y,hy,rfl⟩ := hx.unpack
  obtain ⟨j⟩ := Gliss.exists_of_strict l ht (fun _ => hu (some _))
    (fun _ => hv (some _)) (fun _ => h _) hy
  have soft : a.SoftAt (Band l j.domain) (c.pack (Band l j.domain).incl.w j.u) := by
    obtain ⟨_,hp,hx⟩ := j.soft
    exact ⟨_,hp,c.pack_mem _ hx⟩
  have back (t) :
      (voice l j.domain t).w ∘ c.pack (Band l j.domain).incl.w j.u =
        c.bundle ((voice l j.domain t).w ∘ j.u) := by
    rw [Chroma.map_pack,voice_back]
  have hm := g.raw_majorant he b soft j.center
  simp only [back] at hm
  have hmix := j.mix hm (fun _ hh => g.paid hu he b (c.in_bundle hh))
    (fun _ hh => g.paid hv he b (c.in_bundle hh))
  rw [j.center_eq] at hmix
  linarith

lemma mix : Mix (g.score c) := by
  refine mix_of_slack (fun _ => g.score_nonneg c) ?_
  intro u v d hu hv _ r s hr hs eq h
  rcases hr.eq_or_lt with rfl | hr
  · have : s = 1 := by linarith
    subst s
    simp only [zero_mul,one_mul,zero_add] at h ⊢
    exact g.mono c hv (fun _ => (h _).le)
  rcases hs.eq_or_lt with rfl | hs
  · have : r = 1 := by linarith
    subst r
    simp only [zero_mul,one_mul,add_zero] at h ⊢
    exact g.mono c hu (fun _ => (h _).le)
  have : r = 1-s := by linarith
  subst r
  exact glide c g hu hv ⟨hs, by linarith⟩ h

variable {c} {t : ℝ} {i : a.Key}

lemma relay (hz : TagSynch t g.z c.z) (hd : Mono t i d)
    (hx : x i ∈ safe p t) (ha : ∀ k ≠ i, x k ∈ iDep p t)
    {r} (hr : c.Ghost t i r) (h : x i + r ∈ c.register d i)
    (he : e ∈ g.labels) (b) :
    g.score c d + g.floor ≤ g.raw e b x := by
  obtain ⟨b',j,hj,eq⟩ := hr.past hd.pos hz hx ha b
  obtain ⟨y,hy,ey⟩ := (c.in_spot h).fill hd.deep hd.pos hd.upper eq.symm
  rw [raw, ← g.tests.shift e _ j⁻¹,inv_inv, ← ey]
  exact g.paid hd.deep (g.stable he (inv_mem hj)) b' hy

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
