module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Relations
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Tables non-geometric part

Produce the actual tables needed for algorithmic reduction from
the generic data. This is independent of the specific types of
geometric sources.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Matrix Filter AlgebraicGeometry Module
open ModelQ Groups MumfordTate

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ} {M : ModelQ k}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {A : Type} [CommRing A]
variable {K : IntermediateField ℚ ℂ}

/-! ## flags -/

def Visit.eval (t : A →+* K) : Visit A :=
  Visit.of (algebraMap K ℂ) t 1

namespace Template

section
variable [Core] [NumberField K] (T : Template A n) (t : A →+* K)

lemma bflag_eval (q : FlagIx) :
    T.bflag q (.eval t) = q.sub (T.eval t) RI.hod := by
  have h (x) : (T.eval t).T (.hod x) =
      (T.gsys (algebraMap K ℂ) t).T (hodgeGauge _ x) := by
    rw [← ((Core.sound T).reads t).inl, sysRule_reader_hod]
  cases q <;> simp only [FlagIx.sub,RSys.W,RSys.F,RSys.hodgePiece,h] <;> rfl

lemma dflag_eval (q : FlagIx) :
    T.dflag q (.eval t) = (T.eval t).dRSub (q.sub (T.eval t) RI.hod) := by
  rw [dflag,bflag_eval,RSys.dRSub_eq_glSub,(Core.sound T).eval_P]
  rfl

lemma radius_eval {d} (r : T.Bounded (.eval t) d) :
    Radius (FlagIx.sub (T.eval t) RI.hod) d := by
  rw [← funext (T.bflag_eval t)]
  exact r

end

theorem flag_table [CrossKit] [GenericSources] [FlagFlow] (T : Template M n) :
    ∃ (N : ModelQ k) (e : M ≤ N) (c : FlagTable N n),
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
        c.Reads (T.eval (t.comp (into e))) t := by
  obtain ⟨d,h⟩ := T.eventually_bounded
  obtain ⟨s⟩ := M.complex
  let := ConstructibleMaps.plain n
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,r,W,B,H⟩ := ((eventually_ge_atTop M).and (h.and
    ((eventually_all.mpr fun w : Window d => (FlagFlow.flows s T (.weight w)).square).and
    ((eventually_all.mpr fun w : Window d => T.step_W w).and
    (eventually_all.mpr fun p : Window d => (FlagFlow.flows s T (.hodge p)).square))))).exists
  choose U u using (fun w => W w e)
  choose b st g using (fun w => B w e)
  choose V v using (fun p => H p e)
  have h : Tame.Step (fun x => fun w => b w x) := Tame.Step.pi st
  refine ⟨N,e,⟨2*d, _, h.map (fun f w => f (trimIx d w)),
    fun w => U (trimIx d w), fun p => V (trimIx d p)⟩, ?_⟩
  intro K _ t
  have R := T.radius_eval (t.comp (into e)) (r e (.eval t))
  constructor
  · exact R.bounds
  · funext w
    rw [R.W w]
    exact (T.bflag_eval _ (.weight _)).symm.trans (g _ (.eval t))
  · intro w
    rw [R.W w]
    exact (T.dflag_eval _ (.weight _)).symm.trans (u _ (.eval t)).symm
  · intro p
    rw [RSys.FdR,R.F p]
    exact (T.dflag_eval _ (.hodge _)).symm.trans (v _ (.eval t)).symm

end Template

/-! ## Links -/

namespace SourceLink

variable {X : Sys K n} {Y : Sys K m} {d : ℕ} (L : SourceLink X Y d)

def joint : Matrix (n ⊕ m) (Fin d) ℂ := fromRows L.left L.right

lemma presents (h : FullRank L.joint) (p : Relates.Presents (columns L.joint)) :
    L.Presents :=
  ⟨((Relates.presents_columns _ h).mp p).2, ((Relates.presents_columns _ h).mp p).1⟩

lemma grade {w} (h : FullRank L.joint)
    (p : Relates.Grade (columns L.joint) (X.W RI.hod w) (X.W RI.hod (w-1))) :
    L.EmbedsGr w := by
  obtain ⟨i,e,k⟩ := (Relates.grade_columns _ h _ _).mp p
  exact ⟨i,e,k⟩

lemma exists_link {C D : Matrix (n ⊕ m) (Fin d) ℂ}
    (hc : IsRationalPoint ℚ C) (hd : IsRationalPoint K D)
    (i : FullRank C) (j : FullRank D)
    (e : (X.sum Y).dRSub (columns C) = columns D)
    (b : (X.sum Y).IsSub (columns C)) :
    ∃ L : SourceLink X Y d,
      L.joint = C ∧ L.leftD = D.toRows₁ ∧ L.rightD = D.toRows₂ := by
  obtain ⟨Z,h,g⟩ := RSys.exists_mono_dR hc hd i j e b.stable
  refine ⟨⟨Z,_,_,h.toRows₁,h.toRows₂⟩,?_,?_,?_⟩
  · exact fromRows_toRows C
  · change Z.dR X C.toRows₁ = _
    rw [← matFst_mul, Z.dR_mul (X.sum Y), g, RSys.dR_matFst, matFst_mul]
  · change Z.dR Y C.toRows₂ = _
    rw [← matSnd_mul, Z.dR_mul (X.sum Y), g, RSys.dR_matSnd, matSnd_mul]

end SourceLink

section
variable [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] [ConstructibleMaps.Rel m] [ConstructibleMaps.Discrete m]
variable {T : Template M n} {U : Template M m}

theorem LiftsFlag.table [CrossKit]
    {P : Visit M → Space (n ⊕ m) → Prop}
    (h : LiftsFlag s (T.sum U) P) :
    ∃ (N : ModelQ k) (e : M ≤ N) (c : LinkTable N n m),
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
        ∃ L : SourceLink (T.eval (t.comp (into e))) (U.eval (t.comp (into e))) c.d,
          FullRank L.joint ∧ P (.eval (t.comp (into e))) (columns L.joint) ∧ c.Reads t L := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨J,j,B,st,b,f⟩ := h
  generalize dim :
    finrank ℂ (glSub ((T.sum U).period ((Visit.generic J s).res j).c)
      (B (Visit.generic J s).pt)) = d
  obtain ⟨N,g,k'⟩ := ((eventually_ge_atTop J).and
    (f.lift_columns (dim.trans (Fintype.card_fin d).symm))).exists
  obtain ⟨D,hD⟩ := k' g
  choose! C hC using (fun (V : Space (n ⊕ m)) (h : DefinedOver ℚ (V : Set (n ⊕ m → ℂ))) =>
    h.exists_minj_range (m := Fin d))
  let e := j.trans g
  refine ⟨N,e,⟨d,_,(st.map (fun V => ((C V).toRows₁,(C V).toRows₂))).comp
    (Geo.SA.pt (Sp.map (into g))), D.toRows₁,D.toRows₂⟩, ?_⟩
  intro K _ t
  let v := Visit.eval t
  let r := t.comp (into e)
  let V := B (v.res g).pt
  have sub : ((T.eval r).sum (U.eval r)).IsSub V := by
    rw [← Template.eval]
    exact (b _).1.of_reads ((Core.sound (T.sum U)).reads r)
  have hd : ((T.eval r).sum (U.eval r)).dRSub V = columns (D.map v.c) := by
    rw [← Template.eval, RSys.dRSub_eq_glSub, (Core.sound _).eval_P]
    exact (hD v).2.symm
  obtain ⟨rat,i,gen⟩ := hC V sub.defined (by
    rw [← ((T.eval r).sum (U.eval r)).finrank_dRSub V, hd]
    exact (injective_mulVec_iff_rank _).mp (hD v).1)
  change columns (C V) = V at gen
  rw [← gen] at hd sub
  obtain ⟨L,l,a,z⟩ := SourceLink.exists_link rat
    (isRationalPoint_matrix_iff_range.mpr ⟨D.map t, rfl⟩)
    i (hD v).1 hd sub
  refine ⟨L, ?_, ?_, ?_, a,z⟩
  · exact l.symm ▸ i
  · rw [l,gen]
    exact (b (v.res g)).2
  change (L.joint.toRows₁, L.joint.toRows₂) = _
  rw [l]
  dsimp only [V]
  rw [Visit.res_pt]
  rfl

end

namespace Template

variable [CrossKit] {J : ModelQ k}
variable {T : Template M n} {U : Template J m}

theorem present_table (j : M ≤ J)
    (h : (T.gsys s M.inc).Subquotient (U.gsys s J.inc)) :
    ∃ (N : ModelQ k) (e : J ≤ N) (c : LinkTable N n m),
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
        ∃ L : SourceLink (T.eval (t.comp (into (j.trans e)))) (U.eval (t.comp (into e))) c.d,
          L.Presents ∧ c.Reads t L := by
  let := ConstructibleMaps.plain n
  let := ConstructibleMaps.plain m
  rw [← inc_comp j, ← (T.restricts _).gsys] at h
  obtain ⟨N,e,c,g⟩ := (presents_lifts h).table
  refine ⟨N,e,c,fun K _ t => ?_⟩
  rw [into_trans j e, ← RingHom.comp_assoc, ← (T.restricts _).eval]
  obtain ⟨L,i,p,r⟩ := g K t
  exact ⟨L,L.presents i p,r⟩

theorem grade_table [FlagFlow] (j : M ≤ J)
    {r : Type} [DecidableEq r] [Fintype r] {Z : GSys s r} {w}
    (h : (T.gsys s M.inc).WeightQuot (MumfordTate.hodgeGauge s) w Z)
    {A} (hA : Z.IsHom (U.gsys s J.inc) A) (hi : Function.Injective A.mulVec) :
    ∃ (N : ModelQ k) (e : J ≤ N) (c : LinkTable N n m),
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
        ∃ L : SourceLink (T.eval (t.comp (into (j.trans e)))) (U.eval (t.comp (into e))) c.d,
          L.EmbedsGr w ∧ c.Reads t L := by
  let := ConstructibleMaps.plain n
  let := ConstructibleMaps.plain m
  rw [← inc_comp j, ← (T.restricts _).gsys] at h
  obtain ⟨N,e,c,g⟩ := (grade_lifts h hA hi).table
  refine ⟨N,e,c,fun K _ t => ?_⟩
  rw [into_trans j e, ← RingHom.comp_assoc, ← (T.restricts _).eval]
  obtain ⟨L,i,p,r⟩ := g K t
  rw [bflag_eval,bflag_eval] at p
  exact ⟨L,L.grade i p,r⟩

theorem flow_present [GenericSources] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] [ConstructibleMaps.Rel m] [ConstructibleMaps.Discrete m]
    (j : M ≤ J) (h : (T.gsys s M.inc).Subquotient (U.gsys s J.inc))
    {q} (f : Flows s (U.dflag q)) :
    Flows s (T.dflag q) := by
  rw [← inc_comp j, ← (T.restricts _).gsys] at h
  have g := flow_of_subquotient h f
  apply (Flows.res_iff j).mp
  refine (congrArg (Flows s) (funext fun v => ?_)).mp g
  unfold dflag bflag
  rw [(T.restricts _).period, (T.restricts _).gsys]
  rfl

end Template
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
