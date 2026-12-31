module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Align
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Chart choice near standard; uniqueness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Gauge

variable {n : ℕ} {E R : Type} [CommRing R] {I : ℝ → Ideal R} {x y z : Gauge n E R}

def Vic (I : ℝ → Ideal R) (x y : Gauge n E R) : Prop :=
  ∃ t > 0, Congr (I t) x y

lemma Vic.refl (I : ℝ → Ideal R) (x : Gauge n E R) : Vic I x x :=
  ⟨1,zero_lt_one,.refl ..⟩

lemma Vic.symm : Vic I x y → Vic I y x
  | ⟨_,ht,h⟩ => ⟨_,ht,h.symm⟩

lemma Vic.trans (hi : Antitone I) : Vic I x y → Vic I y z → Vic I x z
  | ⟨_,ht,h⟩, ⟨_,hs,k⟩ => ⟨_,lt_min ht hs,
    (h.mono (hi (min_le_left ..))).trans (k.mono (hi (min_le_right ..)))⟩

end Gauge

namespace FieldSetup.Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

open Gauge (Vic Congr)
attribute [local instance] diagLaw diagApprox

section
variable (p)
abbrev K₀ := Tilt p (Cp p)
abbrev WI := WittVector p (unitBall (K₀ p))
abbrev WR := Witt.Frame p (K₀ p)
abbrev iDep := Tags.integralDepth p (K₀ p)
abbrev dep := Tags.depth p (K₀ p)
end

abbrev tags (z : S.Timbre p) : Tags a.profile (WI p) (WR p) := (a.cue z).tags a.side

lemma depthOK (z) : (a.tags z).DepthOK (dep p) p.val := Tags.witt_depthOK ..

section diag

variable (z : S.Timbre p) (N : Stave S.aux ℤ)

def cmLine (v : a.profile.Vertex) : S.MG (WR p) :=
  dg (column l.perm a.c (a.cue z).z 0 (passed a.arr v))

def cmEnd (i : Bool) := a.cmLine z (a.hi i)

lemma cmLine_succ {r i} (e : a.block r = i) :
    a.cmLine z r.succ =
      a.cmLine z r.castSucc * (a.step r).chord i ((a.tags z).z (.inl r)) := by
  subst i
  rw [cmLine,column,vertex_succ,map_mul]
  have : a.step r = a.arr.step (a.arr.legEquiv r) := a.arr.word_get r
  rw [this]
  rfl

lemma cmLine_lo (i) : a.cmLine z (a.lo i) = a.enter (a.tags z) (a.cmEnd z) i := by
  cases i
  · rfl
  · show a.cmLine z 0 = (a.tags z).F (a.cmLine z (Fin.last _))
    rw [cmLine,cmLine,passed_zero,passed_final,column_final]
    exact ((a.cue z).fit_string a.fits a.side).start

lemma cmLine_eq {i v} (h : a.On i v) :
    a.cmLine z v = (a.run N 0).line (a.tags z) (a.cmEnd z) i v := by
  refine a.block_ind
    (P := fun v => a.cmLine z v = (a.run N 0).line (a.tags z) (a.cmEnd z) i v) ?_ ?_ h
  · rw [cmLine_lo,Dress.line_lo,run_zero]
    exact (by simp)
  · intro r e ih
    rw [a.cmLine_succ z e,Dress.line_succ _ _ _ e,ih]

lemma cm_plays : (a.run N 0).Plays (a.tags z) (a.cmEnd z) (a.cm N z) where
  eqn i := by
    rw [← a.cmLine_eq z N (a.on_hi i),run_Q,map_one,mul_one]
    rfl
  lat h := by rw [← a.cmLine_eq z N h]; rfl
  aux j := by rw [run_zero]; rfl

lemma cmEnd_congr {t} (h : TagSynch t z (fun _ => Tag.residual ..)) :
    Congr (dep p t) (a.cmEnd z false) 1 := by
  rw [Gauge.Congr,cmEnd,cmLine,hi,passed_final,column_final,map_dg,map_one]
  have eq (i) : trim (t / Real.log p.val) ((a.cue z).z i) = trim (t / Real.log p.val) pu := by
    apply trim_iff.mpr
    have e := h (.inl i)
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub,Tag.residual_α,map_natCast] at e
    rw [pu_val]
    exact e
  change dg (vmap (trim (t / Real.log p.val)) _) = _
  rw [DiagApprox.eq (isEnd (a.cue z).clean a.fits.degree) (isEnd_pu a.fits.degree) eq,
    neg_zero,powv_zero,map_one,map_one]

lemma cmEnd_vic : Vic (dep p) (a.cmEnd z false) 1 := by
  obtain ⟨_,ht,h⟩ := TagSynch.residual z
  exact ⟨_,ht,a.cmEnd_congr z h⟩

end diag

/-- Small coordinates (no specified depth). -/
def Soft (w : a.Key → WI p) : Prop :=
  ∃ s > 0, ∀ k, w k ∈ iDep p s

lemma soft_zero : a.Soft 0 := ⟨1,zero_lt_one,fun _ => Ideal.zero_mem _⟩

/-- Criterion for chart value. -/
structure IsSeed (z : S.Timbre p) (N : Stave S.aux ℤ) (w : a.Key → WI p)
    (B : Bool → S.MG (WR p)) (x : a.String z) : Prop extends
    Dress.Plays (a.run N w) (a.tags z) B x where
  vic : Vic (dep p) (B false) 1

def packet (z : S.Timbre p) (N : Stave S.aux ℤ) (w : a.Key → WI p) :
    (Bool → S.MG (WR p)) × a.String z := by
  classical
  exact if h : ∃ b : (Bool → S.MG (WR p)) × a.String z, a.IsSeed z N w b.1 b.2
    then h.choose else ⟨a.cmEnd z,a.cm N z⟩

/-- Chart. Use only on small inputs. -/
def seed (z : S.Timbre p) (N : Stave S.aux ℤ) (w : a.Key → WI p) : a.String z :=
  (a.packet z N w).2

def tip (z : S.Timbre p) (N : Stave S.aux ℤ) (w : a.Key → WI p) :
    Bool → S.MG (WR p) :=
  (a.packet z N w).1

variable {a} {z : S.Timbre p} {N : Stave S.aux ℤ} {w : a.Key → WI p}

namespace IsSeed

variable {B : Bool → S.MG (WR p)} {x : a.String z}

lemma spec (h : a.IsSeed z N w B x) :
    a.IsSeed z N w (a.tip z N w) (a.seed z N w) := by
  have hs : ∃ b : (Bool → S.MG (WR p)) × a.String z, a.IsSeed z N w b.1 b.2 :=
    ⟨(B,x),h⟩
  rw [tip,seed,packet,dite_eq_left hs]
  exact hs.choose_spec

lemma tip_eq (h : a.IsSeed z N w B x) : a.tip z N w = B := by
  obtain ⟨t,ht,c⟩ := h.spec.vic.trans (a.depthOK z).anti h.vic.symm
  exact h.spec.toSolves.eq (a.depthOK z) h.toSolves ht c

lemma seed_eq (h : a.IsSeed z N w B x) : a.seed z N w = x :=
  h.spec.toPlays.unique (by rw [h.tip_eq]; exact h.toPlays)

end IsSeed

lemma cm_isSeed (a : l.Rig) (z N) :
    a.IsSeed z N 0 (a.cmEnd z) (a.cm N z) :=
  ⟨a.cm_plays z N, a.cmEnd_vic z⟩

lemma seed_zero (a : l.Rig) (z N) : a.seed z N 0 = a.cm N z :=
  (a.cm_isSeed z N).seed_eq

lemma tip_zero (a : l.Rig) (z N) : a.tip z N 0 = a.cmEnd z :=
  (a.cm_isSeed z N).tip_eq

lemma align_run {t} {z'} (hz : Tagged (dep p) t (a.tags z) (a.tags z'))
    (N) {w'} (hw : ∀ k, w k - w' k ∈ iDep p (t (a.keyZone k))) :
    Align (dep p) t (a.run N w) (a.tags z) (a.run N w') (a.tags z') :=
  hz.align_run N (fun k => by rw [dep, Tags.comap_depth]; exact hw k)

lemma Soft.isSeed (h : a.Soft w) (z N) : a.IsSeed z N w (a.tip z N w) (a.seed z N w) := by
  obtain ⟨s,hs,hw⟩ := h
  have ok := a.depthOK z
  have al : Align (dep p) (fun _ => s) (a.run N w) (a.tags z) (a.run N 0) (a.tags z) :=
    align_run Tagged.refl N fun k => by simpa using hw k
  obtain ⟨B,hb,c⟩ := al.solve ok (.const a ok.one_lt.le hs) (a.cm_plays z N).toSolves
  exact IsSeed.spec ⟨hb.plays,Vic.trans ok.anti ⟨_,hs,c false⟩ (a.cmEnd_vic z)⟩
