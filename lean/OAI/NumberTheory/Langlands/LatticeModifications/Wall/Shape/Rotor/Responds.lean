module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart

/-!
# Gyrating strings

Extrinsic predicate on lattices (not frames) for compatibility
through a mild rotor. Across a step j the successor lattices
either match (lap=0) or are related through Frobenius (lap=1).
This suffices to identify a string. For an empty slot we instead
ask equality at zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

variable {R : Roster} {S : Shape R} (r : S.Rotor)
  {A : Ordnance S} {B : Ordnance r.dst} {F : FieldOver R.toGround}

def Agrees (C : Scene S F) (D : Scene r.dst F) : Prop :=
  ∀ j, (D.tag (r.panel j)).α = (Witt.frob ^ r.lap j) (C.tag j).α

variable {C : Scene S F} {D : Scene r.dst F}

structure Gyrates (x : C.Strings) (y : D.Strings) : Prop where
  steady (i j) : (r.wheel i).k j = 0 →
    (y i).lat ((r.wheel i).e j).succ = (x i).lat j.succ
  step (i j) : (r.wheel i).k j = 1 →
    (y i).lat ((r.wheel i).e j).succ = (C.tags i).twist ((x i).lat j.succ)
  empty (i) : (S.profile i).word.length = 0 → (y i).lat 0 = (x i).lat 0
  aux (i) : (y i).aux = (x i).aux

lemma exists_agrees (C : Scene S F) : ∃ D, r.Agrees C D := by
  let wanted (i) := (C.tag i).F (r.lap i)
  refine ⟨⟨fun j => wanted (r.panel.symm j)⟩, fun i => ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]; rfl

variable {r}

lemma gyrates_unique (m : r.Mild) {x : C.Strings} {y z : D.Strings}
    (e : r.Gyrates x y) (d : r.Gyrates x z) : y = z := by
  funext i
  refine Tags.String.ext (funext ?_) ((e.aux i).trans (d.aux i).symm)
  have succ (j : (r.dst.profile i).Leg) : (y i).lat j.succ = (z i).lat j.succ := by
    obtain ⟨j,rfl⟩ := (r.wheel i).e.surjective j
    rcases m ⟨i,.inl j⟩ with l | l
    · rw [e.steady _ _ l, d.steady _ _ l]
    · rw [e.step _ _ l, d.step _ _ l]
  refine Fin.cases ?_ succ
  by_cases h : (S.profile i).word.length = 0
  · rw [e.empty _ h,d.empty _ h]
  · have pos : 0 < (r.dst.profile i).word.length :=
      (r.wheel i).len ▸ Nat.pos_of_ne_zero h
    let j : (r.dst.profile i).Leg :=
      ⟨(r.dst.profile i).word.length-1,Nat.sub_lt pos (by decide)⟩
    rw [(y i).start,(z i).start, show Fin.last _ = j.succ from
      Fin.ext (Nat.sub_add_cancel pos).symm,succ]

lemma Mild.agrees_at (m : r.Mild) (ag : r.Agrees C D)
    {q : S.Panel → unitBall F.K} (h : C.At q)
    {w} (e : ∀ i, w (r.panel i) = q i ^ (r.scale i : ℕ)) :
    D.At w := by
  intro j
  obtain ⟨i,rfl⟩ := r.panel.surjective j
  rw [ag,h,e,map_sub,map_natCast]
  rcases m.scale_cases i with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b,zpow_zero,pow_one]; rfl
  · rw [a,b,zpow_one,Witt.frob_teichmuller]

lemma Match.active (M : r.Match A B) (ag : r.Agrees C D)
    (depth : A.depth = B.depth)
    {t} (h : A.Active C t) : B.Active D t := by
  obtain ⟨e,hc⟩ := h.compatible
  obtain ⟨v,hv⟩ := M.offset t e
  exact ⟨h.nonzero,h.small,h.depth.trans depth, v, M.mild.agrees_at ag hc hv⟩

variable {i : R.I} {x : (C.tags i).Framed} {y : (D.tags i).Framed}

/-- Frame-level post compatibility in one slot. -/
structure Beckons (r : S.Rotor) {C : Scene S F} {D : Scene r.dst F}
    (x : (C.tags i).Framed) (y : (D.tags i).Framed) : Prop where
  data : y.data = (r.wheel i).vertex Witt.frob x.data
  steady (j) : (r.wheel i).k j = 0 →
    y.latFrame ((r.wheel i).e j).succ = x.latFrame j.succ
  step (j) : (r.wheel i).k j = 1 →
    y.latFrame ((r.wheel i).e j).succ = (C.tags i).F (x.latFrame j.succ)
  empty : (S.profile i).word.length = 0 → y.close = x.close

lemma Beckons.aux (ag : r.Agrees C D) (b : r.Beckons x y) (j) :
    y.auxFrame j = x.auxFrame j := by
  have d : y.data.before (.inr j) = x.data.before (.inr j) := by rw [b.data]; rfl
  have tag : D.tag ⟨i,.inr j⟩ = C.tag ⟨i,.inr j⟩ := by
    have e := ag ⟨i,.inr j⟩
    rw [lap,zpow_zero] at e
    exact Tag.ext e
  have z : (D.tags i).z (.inr j) = (C.tags i).z (.inr j) := congrArg Tag.z tag
  rw [y.auxFrame_eq,x.auxFrame_eq,d,z]; rfl

lemma beckons_empty (h : (S.profile i).word.length = 0) (x : (C.tags i).Framed) :
    ∃ y : (D.tags i).Framed, r.Beckons x y := by
  obtain ⟨y,d,c,_⟩ := Tags.Framed.exists_framed (D := D.tags i)
    ((r.wheel i).vertex Witt.frob x.data) x.close (fun _ => (C.tags i).F x.close) rfl
    (fun j => False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt ((r.wheel i).len.symm.trans h))))
    (by
      have e := x.close_eq
      rw [show Fin.last _ = (0 : (S.profile i).Vertex) from Fin.ext h, x.latFrame_zero] at e
      exact e)
  refine ⟨y,d,?_,?_,fun _ => c⟩ <;>
    exact fun j => False.elim (Nat.not_lt_zero j.val (lt_of_lt_of_eq j.isLt h))

variable {x : C.Framed} {y : D.Framed}

lemma beckons_gyrates (ag : r.Agrees C D) (b : ∀ i, r.Beckons (x i) (y i)) :
    r.Gyrates x.strings y.strings where
  steady i j h := congrArg _ ((b i).steady j h)
  step i j h := congrArg (Coset.mk _) ((b i).step j h)
  empty i h := by
    change (y i).string.lat _ = (x i).string.lat _
    simp only [Tags.Framed.string_lat, Tags.Framed.latFrame_zero, (b i).empty h]
    rfl
  aux i := funext fun j => congrArg (Coset.mk _) ((b i).aux ag j)

private lemma matrix_full_aux (r : S.Rotor) {L : R.Alg}
    (v : S.atlas ⊤ L) (i : R.I) (G : WittVector R.p L ≃+* WittVector R.p L)
    (h : ∀ z, R.unjet L (R.psi ⊤ L z) = G (R.unjet L z)) :
    r.dst.full ((r.matrix ⊤).app v) i = (r.wheel i).vertex G (S.full v i) :=
  ((r.wheel i).vertex_map (R.psi ⊤ L) G (R.unjet L) h (v i)).symm

lemma matrix_full (r : S.Rotor) {L : R.Alg} [PerfectRing L R.p]
    (v : S.atlas ⊤ L) (i : R.I) :
    r.dst.full ((r.matrix ⊤).app v) i = (r.wheel i).vertex Witt.frob (S.full v i) :=
  matrix_full_aux r v i Witt.frob R.unjet_twist

lemma beckons_pilot (b : ∀ i, r.Beckons (x i) (y i)) :
    y.pilot.data = (r.matrix ⊤).app x.pilot.data := by
  apply r.dst.full_bijective.1
  rw [y.pilot_full]
  funext i
  rw [matrix_full,x.pilot_full]
  exact (b i).data

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

/-!
## Calls represented by string rotation

Orientation: low = rotated, high = old.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} (r : S.Rotor)
  {A : Ordnance S} {B : Ordnance r.dst}
  {L : R.Alg}

/-- Both calls come from active framed scenes with tags and strings
transformed by this rotation. Does not require that these *frames*
transform. -/
def Responds (σ : A.D.Stone → B.D.Stone) (lo : B.Call) (hi : A.Call) : Prop :=
  ∃ F t, ∃ (C : Scene S F) (D : Scene r.dst F)
    (x : C.Framed) (y : D.Framed) (d : A.D.Stone),
    A.Active C t ∧ B.Active D t ∧ r.Agrees C D ∧ r.Gyrates x.strings y.strings ∧
    lo = ⟨F,t,y.pilot,σ d⟩ ∧ hi = ⟨F,t,x.pilot,d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

/-!
## Dial rotation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open Lab
variable {R : Roster} {S : Shape R} (r : S.Rotor) {σ : Type}

def dial (d : Dial S σ) : Dial r.dst σ where
  width := r.width.comp d.width

private lemma dial_ext {d e : Dial S σ} (h : ∀ w, d.width w = e.width w) : d = e := by
  have z : d.width = e.width := LinearMap.ext h
  cases d; cases e; cases z; rfl

lemma dial_left (d : Dial S σ) : r.symm.dial (r.dial d) = d :=
  dial_ext fun _ => r.width_left _

lemma dial_right (d : Dial r.dst σ) : r.dial (r.symm.dial d) = d :=
  dial_ext fun _ => r.width_right _

lemma width_qr (w : S.Panel → ℚ) :
    ∃ v, r.width (qr w) = qr v := by
  refine ⟨fun i => w (r.panel.symm i) / (R.p:ℚ)^r.lap (r.panel.symm i), ?_⟩
  funext i
  obtain ⟨i,rfl⟩ := r.panel.surjective i
  rw [width_panel]
  change (algebraMap ℚ ℝ) _ / _ = (algebraMap ℚ ℝ) (_ / _)
  rw [map_div₀,map_zpow₀,map_natCast,Equiv.symm_apply_apply]

lemma valid_dial {d : Dial S σ} (h : d.Valid) : (r.dial d).Valid where
  nonempty := h.nonempty
  valide a b := r.valid_width (h.valide a b)
  reaches := by
    obtain ⟨w,z,x,hx⟩ := h.reaches
    obtain ⟨v,hv⟩ := r.width_qr w
    exact ⟨v,hv ▸ r.valid_width z,x,(congrArg _ hx).trans hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
