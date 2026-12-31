module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Prefix
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Normal presentation with block boundary gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

abbrev MG {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
    (R : Type) [CommRing R] := Gauge S.n S.Emb R

namespace Scope.Rig

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

lemma exists_on (v) : ∃ i, a.On i v := by
  rcases le_total v a.pivot with h | h
  · exact ⟨true, Fin.zero_le _, h⟩
  · exact ⟨false, h, Fin.le_last _⟩

@[ext]
structure Dress (a : l.Rig) (A : Type) [CommRing A] where
  P : Bool → S.MG A
  Q : Bool → S.MG A
  aux (j : a.profile.Aux) : Gauge (a.profile.dim j + 1) Unit A

variable {A R : Type} [CommRing A] [CommRing R]

def undo : a.profile.Vertex → S.MG A :=
  Fin.cases 1 fun r => (a.step r).swivel (a.block r)

lemma undo_zero : (a.undo 0 : S.MG A) = 1 := rfl
lemma undo_succ (r : a.profile.Leg) :
    (a.undo r.succ : S.MG A) = (a.step r).swivel (a.block r) := rfl

lemma map_undo (f : A →+* R) (v) :
    Gauge.map f (a.undo v) = a.undo v := by
  cases v using Fin.cases <;> simp [undo_zero,undo_succ,Step.map_swivel]

variable {a}

namespace Dress

variable (d : a.Dress A)

/-- Right frame change to trail in block `i`. -/
def adj (i : Bool) (v : a.profile.Vertex) : S.MG A :=
  if v = a.lo i then a.undo v * ((if i then 1 else d.Q true) * d.P i) else a.undo v

lemma adj_succ {r i} (e : a.block r = i) :
    d.adj i r.succ = (a.step r).swivel i := by
  have h := (a.on_cast e).1.trans_lt Fin.castSucc_lt_succ
  rw [adj,ite_eq_right (Ne.symm h.ne),undo_succ,e]

lemma adj_hi (i) : d.adj i (a.hi i) = a.undo (a.hi i) := by
  rw [adj,ite_eq_right (Ne.symm (a.lo_lt i).ne)]

def data : a.profile.VertexData A :=
  (fun
  | .inl r => d.adj (a.block r) r.castSucc * (a.step r).swivel (a.block r)
  | .inr j => d.aux j, a.undo (a.hi false) * d.Q false)

lemma before_leg {r i} (e : a.block r = i) :
    (d.data.before (.inl r) : S.MG A) = d.adj i r.castSucc * (a.step r).swivel i := by
  subst i; rfl

def map (f : A →+* R) : a.Dress R :=
  ⟨fun i => Gauge.map f (d.P i), fun i => Gauge.map f (d.Q i),
   fun j => Gauge.map f (d.aux j)⟩

lemma map_adj (f : A →+* R) (i v) : Gauge.map f (d.adj i v) = (d.map f).adj i v := by
  unfold adj; split_ifs <;> simp [map,map_undo]

lemma map_data (f : A →+* R) : Profile.VertexData.map f d.data = (d.map f).data := by
  apply Profile.VertexData.ext
  · rintro (r|j)
    · change Gauge.map f (d.adj _ _ * (a.step r).swivel _) = _
      rw [map_mul,map_adj,Step.map_swivel]
      rfl
    · rfl
  · change Gauge.map f (a.undo _ * d.Q false) = _
    rw [map_mul,map_undo]; rfl

end Dress

variable [Algebra A R]

def hopF (a : l.Rig) (D : Tags a.profile A R) : Bool → (S.MG R →* S.MG R)
  | true => D.F
  | false => MonoidHom.id _

abbrev enter (a : l.Rig) (D : Tags a.profile A R) (B : Bool → S.MG R) (i : Bool) :=
  a.hopF D i (B (!i))

namespace Dress

open Profile

variable (d : a.Dress A) (D : Tags a.profile A R) (B : Bool → S.MG R)

local notation "ι" => algebraMap A R

/-- Predicted frame at vertex `v` of block `i`. -/
def line (i : Bool) (v : a.profile.Vertex) : S.MG R :=
  a.enter D B i * Gauge.map ι (d.P i) * a.pr D.z i v

lemma line_lo (i) : d.line D B i (a.lo i) = a.enter D B i * Gauge.map ι (d.P i) := by
  rw [line,pr_lo,mul_one]

lemma line_succ {r i} (e : a.block r = i) :
    d.line D B i r.succ =
      d.line D B i r.castSucc * (a.step r).chord i (D.z (.inl r)) := by
  rw [line,line,a.pr_succ _ e,← mul_assoc]

structure Solves : Prop where
  eqn (i : Bool) : B i = d.line D B i (a.hi i) * Gauge.map ι (d.Q i)

def extra (j : a.profile.Aux) :
    Gauge (a.profile.dim j + 1) Unit R :=
  Gauge.map ι (d.aux j) * (a.profile.step (.inr j)).diag (D.z (.inr j))

structure Plays (x : D.String) : Prop extends Solves d D B where
  lat {i v} : a.On i v → x.lat v = Coset.mk A (d.line D B i v)
  aux (j) : x.aux j = Coset.mk A (d.extra D j)

private def raw (v : a.profile.Vertex) : S.MG R :=
  D.F (B false) * (VertexData.map ι d.data).travel D.z v

private lemma raw_succ {r i} (e : a.block r = i) :
    raw d D B r.succ = raw d D B r.castSucc *
      Gauge.map ι (d.adj i r.castSucc * (a.step r).swivel i) * (a.step r).diag (D.z (.inl r)) := by
  rw [raw,VertexData.travel_succ,← mul_assoc,VertexData.move,
    VertexData.before_map,d.before_leg e,← mul_assoc]
  rfl

private lemma raw_block (i)
    (base : raw d D B (a.lo i) * Gauge.map ι (d.adj i (a.lo i)) = d.line D B i (a.lo i)) :
    ∀ {v}, a.On i v → raw d D B v * Gauge.map ι (d.adj i v) = d.line D B i v := by
  refine a.block_ind (P := fun v => raw d D B v * Gauge.map ι (d.adj i v) = d.line D B i v) base ?_
  intro r e ih
  rw [raw_succ _ _ _ e,d.adj_succ e,map_mul,Step.map_swivel,d.line_succ _ _ e,← ih,
    Step.chord,← Step.swivel_diag]
  simp only [mul_assoc]

variable {d D B}

private lemma raw_hi {i} (h : d.Solves D B)
    (eq : raw d D B (a.hi i) * Gauge.map ι (d.adj i (a.hi i)) = d.line D B i (a.hi i)) :
    B i = raw d D B (a.hi i) * Gauge.map ι (a.undo (a.hi i) * d.Q i) := by
  rw [map_mul,← mul_assoc,← d.adj_hi,eq,← h.eqn]

private lemma raw_eq (h : d.Solves D B) (i) :
    ∀ {v}, a.On i v → raw d D B v * Gauge.map ι (d.adj i v) = d.line D B i v := by
  have h₁ : raw d D B (a.lo true) * Gauge.map ι (d.adj true (a.lo true)) =
      d.line D B true (a.lo true) := by
    rw [line_lo]
    simp [adj,lo,raw,undo_zero,enter,hopF]
  intro v
  cases i
  · refine raw_block d D B _ ?_
    rw [line_lo,adj,ite_eq_left rfl,ite_eq_right Bool.false_ne_true,← mul_assoc,
      map_mul,← mul_assoc]
    rw [show a.lo false = a.hi true from rfl,
      ← raw_hi h (raw_block _ _ _ _ h₁ (a.on_hi true))]
    rfl
  · exact raw_block d D B _ h₁

def Solves.frame (h : d.Solves D B) : D.Framed where
  data := d.data
  close := B false
  lang := by
    rw [Tags.trip,VertexData.trip,← mul_assoc]
    exact raw_hi h (raw_eq h false (a.on_hi false))

lemma Solves.frame_lat (h : d.Solves D B) {i v} (hv : a.On i v) :
    h.frame.latFrame v * Gauge.map ι (d.adj i v) = d.line D B i v :=
  raw_eq h i hv

lemma Solves.plays (h : d.Solves D B) : d.Plays D B h.frame.string where
  toSolves := h
  lat hv := by rw [← h.frame_lat hv,Coset.mk_mul_map]; rfl
  aux j := rfl

variable {x y : D.String}

lemma Plays.unique (h : d.Plays D B x) (k : d.Plays D B y) : x = y := by
  ext v
  · obtain ⟨_,hv⟩ := a.exists_on v
    rw [h.lat hv,k.lat hv]
  · rw [h.aux,k.aux]

lemma Plays.lat_hi (h : d.Plays D B x) (i) :
    x.lat (a.hi i) = Coset.mk A (B i) := by
  rw [h.lat (a.on_hi i)]
  conv_rhs => rw [h.eqn i,Coset.mk_mul_map]

variable (d D B)

def stride (i : Bool) : S.MG R :=
  Gauge.map ι (d.P i) * a.bd D.z i * Gauge.map ι (d.Q i)

lemma solves_iff :
    d.Solves D B ↔ ∀ i, B i = a.hopF D i (B (!i)) * d.stride D i := by
  rw [show d.Solves D B ↔ ∀ i, B i = d.line D B i _ * _ from ⟨Solves.eqn, Solves.mk⟩]
  simp only [line,stride,bd,enter,mul_assoc]

def load (i : Bool) : S.MG R :=
  a.hopF D i (d.stride D (!i)) * d.stride D i

variable {d D B}

lemma Solves.step (h : d.Solves D B) :
    ∀ i, B i = a.hopF D i (B (!i)) * d.stride D i := (solves_iff ..).mp h

lemma hop_twice (a : l.Rig) (D : Tags a.profile A R) (i m) :
    a.hopF D i (a.hopF D (!i) m) = D.F m := by cases i <;> rfl

lemma Solves.lang (h : d.Solves D B) (i) :
    B i = D.F (B i) * d.load D i := by
  conv_lhs =>
    rw [h.step i,h.step (!i),Bool.not_not,map_mul,hop_twice,mul_assoc]
  rfl

lemma Solves.unique {B'} (h : d.Solves D B) (k : d.Solves D B') {i}
    (e : B i = B' i) : B = B' := by
  funext j
  by_cases g : j = i
  · exact g ▸ e
  · have : (!j) = i := by cases i <;> cases j <;> simp_all
    rw [h.step j,k.step j,this,e]

lemma solves_of_lang {i b} (h : b = D.F b * d.load D i) :
    ∃ B, d.Solves D B ∧ B i = b := by
  refine ⟨fun j => if j = i then b else a.hopF D j b * d.stride D j,
    (solves_iff ..).mpr ?_, ite_eq_left rfl⟩
  intro j
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl, ite_eq_right (show (!i) ≠ i by cases i <;> decide), map_mul,
      hop_twice, mul_assoc]
    exact h
  · rw [ite_eq_right e, ite_eq_left (show (!j) = i by cases i <;> cases j <;> simp_all)]

variable {A' R' : Type} [CommRing A'] [CommRing R'] [Algebra A' R']
    {D' : Tags a.profile A' R'}

lemma map_stride (f : D.Hom D') (i) :
    Gauge.map f.ambient (d.stride D i) = (d.map f.base).stride D' i := by
  have e : f.ambient.comp ι = (algebraMap A' R').comp f.base :=
    RingHom.ext f.square
  simp only [stride,bd,map_mul,map_pr,← Gauge.map_comp_apply,e,
    show Units.map f.ambient.toMonoidHom ∘ D.z = D'.z from funext f.z,map]

lemma Solves.map (h : d.Solves D B) (f : D.Hom D') :
    (d.map f.base).Solves D' (Gauge.map f.ambient ∘ B) := by
  rw [solves_iff]
  intro i
  rw [Function.comp_apply,Function.comp_apply,h.step i,map_mul,map_stride]
  congr 1
  cases i
  · rfl
  · exact f.F _

lemma Solves.map_frame (h : d.Solves D B) (f : D.Hom D') :
    h.frame.map f = (h.map f).frame := by
  apply Tags.Framed.ext
  · exact d.map_data _
  · rfl

lemma Plays.map (h : d.Plays D B x) (f : D.Hom D') :
    (d.map f.base).Plays D' (Gauge.map f.ambient ∘ B) (x.map f) := by
  rw [h.unique h.toSolves.plays,← Tags.Framed.map_string,h.toSolves.map_frame]
  exact (h.toSolves.map f).plays
