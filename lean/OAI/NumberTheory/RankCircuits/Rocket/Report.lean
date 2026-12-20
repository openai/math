module
public import OAI.NumberTheory.RankCircuits.Harp.Instrument
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Studio
public import OAI.NumberTheory.RankCircuits.Flags.Envelope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open Igneous NSA Growth Arena Dynamo ScaleSeq
set_option synthInstance.maxSize 4096
variable {A : Arena gS} {V : A.Obj} {E : EC.Env}


/-- Charge `c` at this gate is reported through sparse bands,
tightly both at the output and against perturbations. -/
def Report (D : Instrument E V) (s : Score E) (w : Weights)
    (X : Pin → V.Pt) (Y : V.Pt) (c : gS.R) : Prop :=
  ∀ ε : gS.R, 0 < ε → ∃ b, ∃ h : Sparse b,
    D.band h.audible s Y ≤ c + ε ∧
    ∀ Z, c + fid w X Y ≤ D.band h.audible s Z + fid w X Z + ε

namespace Report
variable {D : Instrument E V} {s : Score E} {w : Weights}
    {X : Pin → V.Pt} {Y : V.Pt} {c : gS.R}

/-- The gap inequality supported at `Y`, with room for small errors. -/
lemma strong (r : D.Report s w X Y c) (Z : V.Pt) (ε : gS.R) (d : 0 < ε) :
    ∃ b, ∃ h : Sparse b, D.band h.audible s Y ≤ c + ε ∧
    c + fid w X Y + Y.d Z ^ 2/2 ≤ D.band h.audible s Z + fid w X Z + ε := by
  obtain ⟨t,p,q,cost⟩ : ∃ t : gS.R, 0 < t ∧ t ≤ 1 ∧ t*(Y.d Z)^2 ≤ ε :=
    ⟨min 1 (ε/((Y.d Z)^2+1)),by cash,by cash,by cash⟩
  obtain ⟨b,h,u,v⟩ := r (t*ε/4) (by cash)
  refine ⟨b,h,u.trans (by cash),?_⟩
  apply le_of_mul_le_mul_left _ p
  cash [v (Y.seg Z t),(D.band h.audible s).convex Y Z p.le q,fid_seg w X Y Z p.le q]

/-- Exact gap against an all-band competitor. -/
lemma gap (r : D.Report s w X Y c) (Z : V.Pt) {a}
    (p : ∀ b, ∀ h : Sparse b, D.band h.audible s Z ≤ a) :
    c + fid w X Y + Y.d Z ^ 2/2 ≤ a + fid w X Z := by
  apply le_of_forall_pos_le_add
  intro ε d
  obtain ⟨b,h,_,v⟩ := r.strong Z ε d
  cash [p b h]

lemma gap_same (r : D.Report s w X Y c) (Z : V.Pt)
    (p : ∀ b, ∀ h : Sparse b, D.band h.audible s Z ≤ D.band h.audible s Y) :
    fid w X Y + Y.d Z ^ 2/2 ≤ fid w X Z := by
  apply le_of_forall_pos_le_add
  intro ε d
  obtain ⟨b,h,u,v⟩ := r.strong Z (ε/2) (by cash)
  cash [p b h]

lemma passive (r : D.Report s w X Y c) (T : Envelope V)
    (p : ∀ b, ∀ h : Sparse b, D.band h.audible s (T.P Y) ≤ D.band h.audible s Y) :
    T.D Y ≤ w.E (fun i => T.D (X i)) :=
  T.innovation Y w X (r.gap_same _ p)

lemma permute (r : D.Report s w X Y c) (j : V.Aut)
    (p : ∀ b, ∀ h : Sparse b, ∀ x, D.band h.audible s (j x) = D.band h.audible s x) :
    D.Report s w (fun i => j (X i)) (j Y) c := by
  intro ε d
  obtain ⟨b,h,u,v⟩ := r ε d
  refine ⟨b,h, by rw [p b h]; exact u, ?_⟩
  intro Z
  obtain ⟨U,rfl⟩ := j.bijective.2 Z
  simpa only [p b h,fid,j.d] using v U

open Tally in
lemma move (r : D.Report s w X Y c) (j : V.Aut)
    (p : ∀ b, ∀ h : Sparse b, ∀ x, D.band h.audible s (j x) = D.band h.audible s x) :
    Y.d (j Y) ≤ w.E (fun i => (X i).d (j (X i))) := by
  have a := r.gap_same (j Y) fun b h => (p b h Y).le
  have g := (r.permute j p).gap_same Y fun b h => (p b h Y).ge
  rw [(j Y).d_comm] at g
  have u : fid w (fun i => j (X i)) Y + fid w X (j Y) ≤
      fid w X Y + fid w (fun i => j (X i)) (j Y) +
      Y.d (j Y) * w.E (fun i => (X i).d (j (X i))) := by
    unfold fid
    focus_sum; intro i
    cash [Y.d_quad (j Y) (X i) (j (X i))]
  have nn : 0 ≤ w.E (fun i => (X i).d (j (X i))) := by focus_sum; intro; cash
  cash

end Report
end OAI.NumberTheory.RankCircuits.Harp.Instrument
