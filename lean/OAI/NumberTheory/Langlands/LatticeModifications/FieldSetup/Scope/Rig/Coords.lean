module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dress

/-!
# Chart parameters; gathering upper perturbations in a block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

abbrev astep (j : a.profile.Aux) : Step (a.profile.dim j + 1) Unit :=
  a.profile.step (.inr j)

/-- Combined chart coordinates. -/
abbrev Key :=
  ((i : Bool) × (std S.n i).Root × S.Emb) ⊕ ((j : a.profile.Aux) × (a.astep j).UpperIdx)

variable {A R : Type}

def leg (w : a.Key → A) (i : Bool) : (std S.n i).Strip S.Emb A :=
  fun r e => w (.inl ⟨i,r,e⟩)

def aux (w : a.Key → A) (j : a.profile.Aux) : (a.astep j).UpperIdx → A :=
  fun r => w (.inr ⟨j,r⟩)

def keying (m : (i : Bool) → (std S.n i).Strip S.Emb A)
    (n : (j : a.profile.Aux) → (a.astep j).UpperIdx → A) : a.Key → A
  | .inl ⟨i,r,e⟩ => m i r e
  | .inr ⟨j,r⟩ => n j r

variable [CommRing A] [CommRing R]

/-- The lift of a CM basis in a coefficient ring. -/
def capo (N : Stave S.aux ℤ) (A : Type) [CommRing A] (j : a.profile.Aux) :
    Gauge (a.profile.dim j + 1) Unit A :=
  Gauge.map (n := a.profile.dim j + 1) (Int.castRingHom A) (N j)

def run (N : Stave S.aux ℤ) (w : a.Key → A) : a.Dress A :=
  ⟨fun i => (a.leg w i).u, 1, fun j => a.capo N A j * (a.astep j).upper (a.aux w j)⟩

section run

variable (N : Stave S.aux ℤ) (w : a.Key → A)

lemma run_P (i) : (a.run N w).P i = (a.leg w i).u := rfl
lemma run_Q (i) : (a.run N w).Q i = 1 := rfl
lemma run_aux (j) :
    (a.run N w).aux j = a.capo N A j * (a.astep j).upper (a.aux w j) := rfl

lemma map_capo (f : A →+* R) (j) : Gauge.map f (a.capo N A j) = a.capo N R j := by
  erw [capo,capo,← Gauge.map_comp_apply,Subsingleton.elim (f.comp _) (Int.castRingHom R)]

lemma map_run (f : A →+* R) : (a.run N w).map f = a.run N (f ∘ w) := by
  apply Dress.ext
  · funext i; exact (a.leg w i).u_along _
  · funext i; exact map_one _
  · funext j
    change Gauge.map f (a.capo N A j * (a.astep j).upper _) = _
    rw [map_mul,map_capo,Step.map_upper]
    rfl

lemma run_zero :
    a.run N (0 : a.Key → A) = ⟨1,1,a.capo N A⟩ := by
  apply Dress.ext
  · funext i; exact Strip.u_zero
  · rfl
  · funext j; change a.capo N A j * (a.astep j).upper 0 = _
    rw [Step.upper_zero,mul_one]

end run

section collect

variable [Algebra A R] {a}
variable {d : a.Dress A} {D : Tags a.profile A R}
    {δ : a.profile.SliceIdx → A} {x : D.Framed}

local notation "ι" => algebraMap A R

private def trail (d : a.Dress A) (x : D.Framed) (i : Bool) (v : a.profile.Vertex) : S.MG R :=
  x.latFrame v * Gauge.map ι (d.adj i v)

private lemma trail_succ (h : x.data = d.data.shift δ) {r i} (e : a.block r = i) :
    trail d x i r.succ = trail d x i r.castSucc *
      Gauge.map ι ((a.step r).pluck i (fun j => δ ⟨.inl r,j⟩)).u *
      (a.step r).chord i (D.z (.inl r)) := by
  rw [trail,x.latFrame_succ,h,Profile.VertexData.before_shift,d.before_leg e,d.adj_succ e,
    Step.map_swivel,trail]
  rw [mul_assoc (_ : S.MG A),map_mul]

  conv_rhs => rw [mul_assoc,← Step.bend _ _ (a.rank r)]
  simp only [mul_assoc]

private def crest (d : a.Dress A) (x : D.Framed) (i : Bool) :=
  trail d x i (a.hi i) * (a.bd D.z i)⁻¹

private lemma gather_strip (h : x.data = d.data.shift δ)
    (i : Bool) (I : Ideal A)
    (small : ∀ r, a.block r = i → ∀ j, δ ⟨.inl r,j⟩ ∈ I) :
    ∀ {v}, a.On i v →
    ∃ y : (std S.n i).Strip S.Emb A, y.Small I ∧
      trail d x i v * Gauge.map ι y.u = crest d x i * a.pr D.z i v := by
  intro v hv
  refine a.block_rev (P := fun v =>
    ∃ y : (std S.n i).Strip S.Emb A, y.Small I ∧
      trail d x i v * Gauge.map ι y.u = crest d x i * a.pr D.z i v) ?_ ?_ hv
  ·
    refine ⟨0,fun _ _ => I.zero_mem,?_⟩
    rw [Strip.u_zero, map_one, mul_one,crest,bd,inv_mul_cancel_right]
  · intro r e ih
    obtain ⟨y,sy,eq⟩ := ih
    refine ⟨_, ((a.step r).small_pluck i _ (small r e)).combine
      ((a.step r).small_reel i (D.tag (.inl r)) sy), ?_⟩
    rw [trail_succ h e,mul_assoc,Step.chord_mul _ _ (a.rank r) _ (D.z_val _).symm,
      ← mul_assoc, a.pr_succ _ e, ← mul_assoc (crest d x i),mul_left_inj] at eq
    rw [Strip.u_combine,map_mul,← mul_assoc,eq]

variable {N : Stave S.aux ℤ} {w : a.Key → A}

private def land (a : l.Rig) {D : Tags a.profile A R} (x : D.Framed) (i : Bool) :=
  x.latFrame (a.hi i) * Gauge.map ι (a.undo (a.hi i))

private lemma land_close (h : x.data = (a.run N w).data.shift δ) :
    land a x false = x.close := by
  rw [x.close_eq,h,Profile.VertexData.last_shift]
  unfold land
  congr 2
  change _ = a.undo _ * 1
  rw [mul_one]

private lemma trail_lo (h : x.data = (a.run N w).data.shift δ) (i) :
    trail (a.run N w) x i (a.lo i) =
      a.enter D (land a x) i * Gauge.map ι ((a.run N w).P i) := by
  rw [trail,Dress.adj,ite_eq_left rfl,run_Q,ite_self,one_mul,map_mul,← mul_assoc]
  cases i
  · rfl
  · simp [lo,undo_zero,enter,hopF,land_close h]

variable (a)

abbrev Zone := Bool ⊕ a.profile.Aux

def keyZone : a.Key → a.Zone
  | .inl ⟨i,_,_⟩ => .inl i
  | .inr ⟨j,_⟩ => .inr j

def panelZone : a.profile.Panel → a.Zone
  | .inl r => .inl (a.block r)
  | .inr j => .inr j

variable {a}

/-- Gather upper perturbations into new chart coordinates, with the same
block-end frames and with zone-wise control. -/
theorem gather (h : x.data = (a.run N w).data.shift δ)
    (I : a.Zone → Ideal A)
    (small : ∀ j, δ j ∈ I (a.panelZone j.1)) :
    ∃ w' B, (∀ k, w' k - w k ∈ I (a.keyZone k)) ∧ B false = x.close ∧
      (a.run N w').Plays D B x.string := by
  have g (i : Bool) {v} (hv : a.On i v) := gather_strip h i (I (.inl i))
    (fun r e j => e ▸ (show δ ⟨.inl r,j⟩ ∈ I (.inl (a.block r)) from small ⟨.inl r,j⟩)) hv
  choose y sy ey using fun i => g i (a.on_lo i)
  let dw (j : a.profile.Aux) (r : (a.astep j).UpperIdx) := δ ⟨.inr j,r⟩
  let w' := a.keying (fun i => (a.leg w i).combine (y i)) (fun j => a.aux w j + dw j)
  have pl (i) : (a.run N w').P i = (a.run N w).P i * (y i).u := Strip.u_combine _ _

  have line (i v) :
      (a.run N w').line D (land a x) i v =
      crest (a.run N w) x i * a.pr D.z i v := by
    specialize ey i
    rw [pr_lo,mul_one,trail_lo h] at ey
    rw [Dress.line, pl,map_mul,← mul_assoc,ey]
  refine ⟨w',land a x, ?_, land_close h, ⟨⟨?_⟩, ?_, ?_⟩⟩
  · rintro (⟨i,r,e⟩|⟨j,r⟩)
    · show (a.leg w' i) r e - (a.leg w i) r e ∈ I (.inl i)
      refine (Strip.congr_u _ _ _).mp ?_ r e
      rw [← a.run_P N, pl,run_P]
      simpa only [mul_one] using
        Gauge.Congr.mul (Gauge.Congr.refl _ (a.leg w i).u) ((Strip.small_iff ..).mp (sy i))
    · change a.aux w j r + dw j r - a.aux w j r ∈ _
      rw [add_sub_cancel_left]
      exact small ⟨.inr j,r⟩
  · intro i
    rw [line,run_Q,map_one,mul_one,crest, bd, inv_mul_cancel_right,trail,Dress.adj_hi]; rfl
  · intro i v hv
    obtain ⟨s,-,eq⟩ := g i hv
    rw [line,← eq,trail,Coset.mk_mul_map,Coset.mk_mul_map]; rfl

  · intro j
    have aux : x.data.before (.inr j) = (a.run N w').aux j := by
      rw [h,Profile.VertexData.before_shift,run_aux]
      change (a.run N w).aux j * (a.astep j).upper (dw j) =
        a.capo N A j * (a.astep j).upper (a.aux w j + dw j)
      rw [run_aux,Step.upper_add,mul_assoc]
    rw [Tags.Framed.string_aux,x.auxFrame_eq,aux]
    rfl

end collect
