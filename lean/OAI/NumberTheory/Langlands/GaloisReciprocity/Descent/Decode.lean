module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Elements
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Pulse
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Decoding partial returns off one tag

We encode partial returns in the measured trace itself. This makes for
direct synthesis: for each displacement in the range needed, we can
hear the partial returns and immediately recombine for the full return at
the very same displacement. In another application, we use the partial returns
for a descent to fields.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open Extensions

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Cycle Pulse LocalMaps GlobalLanglandsGroup

/-!
## Measuring all partial returns at a displacement

We can choose a tag so that equality of a single tagged trace
suffices for equality of *all* partial returns at that power. Then
we can get equality of a full trace at that power (incorporating
Artin multiplicities).
-/

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {e : ClosureHom ℚ F} {r : ClosureHom ℚ E}
  {p : ℕ} [Fact p.Prime]

private theorem unramified_cancel
    {ι : QpBar p ≃+* ℂ} {u : FinPlace F} {Y : FRep (QpBar p) (AbsGal F)}
    {P Q : Param (ZF K e)} (hm : MatchAt ι Y Q u) (hd : Y.dim = 1)
    (h : ((P * Q).locFin u).Unramified) : (P.locFin u).Unramified := by
  have hq : Q.locFin u ≠ 0 := by
    rw [Ne, ← Param.dim_eq_zero_iff, Param.dim_comp, ← Param.card_gFrobRoots Q u,
      hm.2, Multiset.card_map, FRep.gFrobRoots, FRep.card_roots, hd]
    exact one_ne_zero
  rw [mul_comm, Param.locFin, Param.comp_mul] at h
  exact (Param.TrivialOn.trivialOn_mul _ hm.1 hq).mp h

variable [SatakeAPI K] [LocCompatible K] [LocMackey K] [IndFrobAPI]
  (a : MotionArc K r e) (ι : QpBar p ≃+* ℂ)
  (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e))

/-- For a single choice of tag Y, at any of the prescribed places and
any of the prescribed displacements n, assuming the tagged induced
parameter is unramified there, if the single tagged trace
matches, so do all the partial returns at that displacement
(the vector of traces from cycles returning at n, weighted by cycle
lengths). -/
private theorem hear [GrunwaldAPI] (s : Set (FinPlace E)) (hs : s.Finite)
    (hv : ∀ v ∈ s, v.UnramOf a.f.base)
    (hX : ∀ u : FinPlace F, u.restrict a.f.base ∈ s → X.Good u) (N : ℕ) :
    ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
      let Z := (X.tensor Y).galInd a.f
      let Q := (P * aut K e ι Y).ind a.map
      (∀ v ∈ s, Z.Good v) ∧
      ∀ v ∈ s, (Q.locFin v).Unramified →
        (∀ w : FinFiber a.f.base v, (P.locFin w.val).Unramified) ∧
        ∀ n ∈ Set.Ioc 0 N, (Q.gFrobRoots v).powerSum n = (roots ι Z v).powerSum n →
          row P.gFrobRoots n = (row (roots ι X) n : FinFiber a.f.base v → ℂ) := by
  -- Scaling: in the rational measurement this is for reading with
  -- the weight- and dimension-normalized trace .
  classical
  let mass (v : FinPlace E) (n : ℕ) : ℂ :=
    (((roots ι (X.galInd a.f) v).map fun z => ‖z‖ ^ n).sum : ℝ)
  let c (v) (n) := if mass v n = 0 then 1 else (mass v n)⁻¹
  have hc (v) (n) : c v n ≠ 0 := by
    unfold c
    split
    · exact one_ne_zero
    · exact inv_ne_zero ‹_›
  -- Vocabulary containing both sides
  let D (v) (n) :=
    Set.range (row P.gFrobRoots n : FinFiber a.f.base v → ℂ) ∪
      Set.range (row (roots ι X) n : FinFiber a.f.base v → ℂ)
  obtain ⟨Y, hd, ho, hu, reader, hi⟩ := encode ι a.f.base s hs N c D
    (fun _ _ => (Set.finite_range _).union (Set.finite_range _))
  refine ⟨Y, hd, ho, ?_⟩
  intro Z Q
  have hZ (v) (h : v ∈ s) : Z.Good v := by
    apply FRep.good_galInd _ (hv v h)
    rintro u rfl
    exact (hX u h).tensor ⟨(hX u h).1, hu u h⟩
  refine ⟨hZ, ?_⟩
  intro v h hQ
  have hm (w : FinFiber a.f.base v) : MatchAt ι Y (aut K e ι Y) w.val :=
    MatchAt.artin K e ι ho (hu w.val (by rwa [w.property]))
  constructor
  · exact fun w => unramified_cancel (hm w) hd (unramified_of_ind a _ hQ w)
  · intro n hn tr
    rw [param_send a hQ (t := roots ι Y) (fun w => (hm w).2), gal_send ι (hZ v h).2] at tr
    have hx : row P.gFrobRoots n ∈ rows a.f.base v n (D v n) :=
      row_mem fun w => .inl ⟨w, rfl⟩
    have hy : row (roots ι X) n ∈ rows a.f.base v n (D v n) :=
      row_mem fun w => .inr ⟨w, rfl⟩
    apply pad_injective (hc v n) n
    -- Same reader, same input
    rw [← hi v h n hn _ hx, ← hi v h n hn _ hy, tr]

/-- Incorporate the Artin multiplicity space. For each power the full
trace matches if all the partial returns at that power matched. -/
private theorem playback {v : FinPlace E} (hv : v.UnramOf a.f.base)
    (hX : ∀ w : FinFiber a.f.base v, X.Good w.val)
    (hP : ∀ w : FinFiber a.f.base v, (P.locFin w.val).Unramified)
    (W : FRep (QpBar p) (AbsGal F)) (ho : W.OpenKer)
    (hW : ∀ w : FinFiber a.f.base v, W.Good w.val) :
    let Z := (X.tensor W).galInd a.f
    let Q := (P * aut K e ι W).ind a.map
    (Q.locFin v).Unramified ∧
    ∀ n, row P.gFrobRoots n = (row (roots ι X) n : FinFiber a.f.base v → ℂ) →
      (Q.gFrobRoots v).powerSum n = (roots ι Z v).powerSum n := by
  intro Z Q
  have hm (w : FinFiber a.f.base v) : MatchAt ι W (aut K e ι W) w.val :=
    MatchAt.artin K e ι ho (hW w).2
  have hZ : Z.Good v :=
    FRep.good_galInd _ hv fun u hu => (hX ⟨u, hu⟩).tensor (hW ⟨u, hu⟩)
  have hQ : (Q.locFin v).Unramified :=
    (MatchAt.unramified_ind_iff a hv).mpr fun u hu => by
      rw [Param.locFin, Param.comp_mul]
      exact Param.TrivialOn.mul (hP ⟨u, hu⟩) (hm ⟨u, hu⟩).1
  constructor
  · exact hQ
  · intro n hn
    rw [param_send a hQ (t := roots ι W) (fun w => (hm w).2), gal_send ι hZ.2, hn]

end

/-!
## Spectra
-/

-- Finite version of P8's eq_of_pos_power.
private theorem spectra {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n ∈ Set.Ioc 0 (s.card + t.card), s.powerSum n = t.powerSum n) : s = t := by
  classical
  have e : s + Multiset.replicate t.card 0 = t + Multiset.replicate s.card 0 := by
    apply Multiset.eq_of_powerSum_eq _ _ (by simp [add_comm])
    intro n hn hn'
    rw [Multiset.add_powerSum, Multiset.add_powerSum, h n ⟨hn, by simpa using hn'⟩]
    simp [Multiset.powerSum, hn.ne']
  have ee := congrArg (Multiset.count 0) e
  simp [Multiset.count_eq_zero.mpr hs, Multiset.count_eq_zero.mpr ht] at ee
  rw [ee] at e
  exact add_right_cancel e

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

section

variable {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)} {P : Param (ZF K e)}
  {v : FinPlace F}

private theorem traces (h : MatchAt ι X P v) (n : ℕ) :
    (P.gFrobRoots v).powerSum n = (roots ι X v).powerSum n := by
  rw [roots, h.2]

private theorem of_traces (hu : (P.locFin v).Unramified)
    (h : ∀ n ∈ Set.Ioc 0 (P.dim + X.dim),
      (P.gFrobRoots v).powerSum n = (roots ι X v).powerSum n) :
    MatchAt ι X P v := by
  refine ⟨hu, spectra (P.zero_notMem_gFrobRoots _) ?_ ?_⟩
  · simp [FRep.gFrobRoots]
  rw [Param.card_gFrobRoots, Multiset.card_map,
    show (X.gFrobRoots v).card = X.dim from X.card_roots _]
  exact h

end

variable [LocCompatible K] [LocMackey K] [SatakeAPI K]
  [IndFrobAPI] [GrunwaldAPI]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {e : ClosureHom ℚ F} {r : ClosureHom ℚ E}

/-- Single-tag decoding for full returns. We identify all partial
returns of X at each displacement with those of P, through the
range of displacements needed for Newton. This gives the match even
incorporating Artin multiplicities W. -/
theorem decode_full (a : MotionArc K r e)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e))
    (W : FRep (QpBar p) (AbsGal F)) (ho : W.OpenKer)
    (s : Set (FinPlace E)) (hs : s.Finite)
    (hv : ∀ v ∈ s, v.UnramOf a.f.base)
    (hX : ∀ u : FinPlace F, u.restrict a.f.base ∈ s → X.Good u)
    (hW : ∀ u : FinPlace F, u.restrict a.f.base ∈ s → W.Good u) :
    ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
      let Z := (X.tensor Y).galInd a.f
      (∀ v ∈ s, Z.Good v) ∧
      ∀ v ∈ s, ReadAt ι Z ((P * aut K e ι Y).ind a.map) v →
        MatchAt ι ((X.tensor W).galInd a.f) ((P * aut K e ι W).ind a.map) v := by
  -- Number of full returns we need
  let N := ((P * aut K e ι W).ind a.map).dim + ((X.tensor W).galInd a.f).dim
  obtain ⟨Y, hd, hy, hg, hh⟩ := hear a ι X P s hs hv hX N
  refine ⟨Y, hd, hy, hg, ?_⟩
  intro v h hm
  obtain ⟨hP, pulses⟩ := hh v h hm.1
  have mem (w : FinFiber a.f.base v) : w.val.restrict a.f.base ∈ s :=
    w.property.symm ▸ h
  obtain ⟨hu, back⟩ := playback a ι X P (hv v h)
    (fun w => hX _ (mem w)) hP W ho (fun w => hW _ (mem w))
  refine of_traces hu fun n hn => back n (pulses n hn ?_)
  -- This single pulse at n suffices.
  rw [Param.gFrobRoots, Param.powerSum_roots, roots, Multiset.powerSum_map,
    FRep.gFrobRoots, FRep.powerSum_roots]
  exact hm.2 n

/-- Single-tag decoding for field descent. -/
theorem decode (a : MotionArc K r e)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e))
    (s : Set (FinPlace E)) (hs : s.Finite)
    (hv : ∀ v ∈ s, v.UnramOf a.f.base)
    (hX : ∀ u : FinPlace F, u.restrict a.f.base ∈ s → X.Good u) :
    ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
      let Z := (X.tensor Y).galInd a.f
      (∀ v ∈ s, Z.Good v) ∧
      ∀ v ∈ s, MatchAt ι Z ((P * aut K e ι Y).ind a.map) v →
        ∀ u : FinPlace F, u.restrict a.f.base = v → MatchAt ι X P u := by
  -- Bound for how far out we need partial returns
  have ht : ((FinPlace.restrict · a.f.base) ⁻¹' s).Finite :=
    hs.preimage' fun v _ => FinPlace.finite_fiber _ v
  obtain ⟨N, hN⟩ := (ht.image fun u => u.inertiaDegOf a.f.base * (P.dim + X.dim)).bddAbove
  obtain ⟨Y, hdim, hy, hg, hh⟩ := hear a ι X P s hs hv hX N
  refine ⟨Y, hdim, hy, hg, ?_⟩
  intro v h hm u hu
  obtain ⟨hP, pulses⟩ := hh v h hm.1
  refine of_traces (hP ⟨u, hu⟩) fun n hn => ?_
  have hd := u.inertiaDegOf_pos a.f.base
  have hr : u.inertiaDegOf a.f.base * n ∈ Set.Ioc 0 N :=
    ⟨Nat.mul_pos hd hn.1,
      (Nat.mul_le_mul_left _ hn.2).trans (hN ⟨u, by rwa [Set.mem_preimage, hu], rfl⟩)⟩
  have hp := congr_fun (pulses _ hr (traces hm _)) ⟨u, hu⟩
  simp only [row, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd] at hp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
