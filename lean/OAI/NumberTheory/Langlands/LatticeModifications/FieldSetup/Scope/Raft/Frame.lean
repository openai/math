module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Heel

/-!
# Framing a seam solution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft)

variable {A R : Type} [CommRing A] [CommRing R]

/-- Right frame after applying all seam gauges at the vertex. -/
def post (C : a.profile.Vertex → S.MG R) (J : l.Tack → Gauge S.n Unit R) (v : a.profile.Vertex) :
    S.MG R :=
  Gauge.gatherParts (fun e => J ⟨e, decide (v < a.cut e)⟩ * Gauge.portion e (C v))

def hinge (G : l.Tack → Gauge S.n Unit A) (v : a.profile.Vertex) : S.MG A :=
  Gauge.gatherParts (fun e =>
    (if v = 0 then G ⟨e, true⟩ else 1) * if v = a.cut e then G ⟨e, false⟩ else 1)

/-- Swivel for the edge immediately left. -/
def elbow : a.profile.Vertex → S.MG A :=
  Fin.cases 1 (fun i => (a.step i).swivel (a.bank i))

/-- Vertex's actual transition, from latFrame to right frame. -/
def clasp (G : l.Tack → Gauge S.n Unit A) (v : a.profile.Vertex) : S.MG A :=
  a.elbow v * a.hinge G v

def clew (G : l.Tack → Gauge S.n Unit A) (u : a.Jibs A) : a.profile.VertexData A :=
  (fun
    | .inl i => a.clasp G i.castSucc * (a.step i).swivel (a.bank i)
    | .inr i => (a.profile.step (.inr i)).upper (u i), a.clasp G (Fin.last _))

variable [Algebra A R]
local notation "ι" => Gauge.map (algebraMap A R)

structure Seams (D : Tags a.profile A R) (C : a.profile.Vertex → S.MG R)
    (J : l.Tack → Gauge S.n Unit R) (G : l.Tack → Gauge S.n Unit A) : Prop where
  perm : D.perm = l.perm
  start : C 0 = D.F (C (Fin.last _))
  plank (i) : C i.succ = C i.castSucc * (a.step i).chord (a.bank i) (D.z (.inl i))
  seam (r) :
    J r * Gauge.portion r.e (C (a.lo r)) =
      incoming D.frob J r * Gauge.portion r.e (C (a.lo r)) * ι (G r)

namespace Seams

variable {a}
variable {D : Tags a.profile A R} {C : a.profile.Vertex → S.MG R}
  {J : l.Tack → Gauge S.n Unit R} {G : l.Tack → Gauge S.n Unit A}
  (h : a.Seams D C J G)
include h

private lemma post_on (r : l.Tack) {v} (hv : a.On r v) :
    Gauge.portion r.e (a.post C J v) =
    J r * Gauge.portion r.e (C v) *
      ι (if r.i ∧ v = a.cut r.e then G ⟨r.e, false⟩ else 1) := by
  rw [post, Gauge.portion_gather]
  rcases r with ⟨e, _|_⟩
  · simp [not_lt.mpr (show a.cut e ≤ v from hv.1)]
  rcases (show v ≤ a.cut e from hv.2).eq_or_lt with eq|lt
  · subst v
    simpa [incoming, breech, Tack.aft, lo] using h.seam ⟨e, false⟩
  · simp [lt, lt.ne]

private lemma post_zero :
    a.post C J 0 = D.F (a.post C J (Fin.last _)) * ι (a.clasp G 0) := by
  apply Gauge.portion_ext
  intro e
  have z : J ⟨e, true⟩ * Gauge.portion e (C 0) =
      Gauge.portion e (D.F (a.post C J (Fin.last _))) * ι (G ⟨e, true⟩) := by
    rw [show J ⟨e, true⟩ * Gauge.portion e (C 0) = _ from h.seam ⟨e, true⟩]
    simp [lo, h.start, incoming, breech, Tack.aft, Gauge.portion_shiftMap, Tags.F, post,
      Gauge.portion_gather, h.perm, not_lt.mpr (Fin.le_last _)]
  have p : a.On ⟨e, true⟩ 0 := a.on_lo _
  have w := h.post_on _ p
  dsimp only at w
  rw [w, z, mul_assoc, map_mul (Gauge.portion e), Gauge.portion_map]
  simp [clasp, elbow, hinge, Gauge.portion_gather]
  split <;> simp

private lemma post_succ (i : a.profile.Leg) :
    a.post C J i.succ = a.post C J i.castSucc *
      (a.step i).chord (a.bank i) (D.z (.inl i)) * ι (a.hinge G i.succ) := by
  apply Gauge.portion_ext
  intro e
  have w := h.post_on ⟨e, a.lane e i⟩ (a.on_succ (i := i) rfl)
  dsimp only at w
  rw [w, h.plank, map_mul, map_mul, map_mul, post, Gauge.portion_gather]
  have cmp : (i.castSucc < a.cut e) = (i.succ ≤ a.cut e) := rfl
  have endp : i.succ ≤ a.cut e ∧ i.succ = a.cut e ↔ i.succ = a.cut e :=
    ⟨And.right, fun h => ⟨h.le, h⟩⟩
  simp [Gauge.portion_map, hinge, Gauge.portion_gather, lane, cmp, endp, mul_assoc]

open Tags

/-- Framed solution; right frame at each vertex is obtained by clasp. -/
theorem frame (u : a.Jibs A) :
    ∃ x : D.Framed, x.data = a.clew G u ∧ x.close = a.post C J (Fin.last _) ∧
      (∀ v, x.latFrame v * ι (a.clasp G v) = a.post C J v) ∧
      ∀ (r : l.Tack) (v), a.On r v →
        Coset.portion r.e (x.string.lat v) = Coset.mk _ (J r * Gauge.portion r.e (C v)) := by
  let g (v) := a.post C J v * (ι (a.clasp G v))⁻¹
  obtain ⟨x, f, c, b⟩ := Framed.exists_framed (D := D) (a.clew G u)
    (a.post C J (Fin.last _)) g (by unfold g; rw [h.post_zero, mul_inv_cancel_right])
    (by
      intro i
      change g i.succ = g i.castSucc *
        ι (a.clasp G i.castSucc * (a.step i).swivel (a.bank i)) *
          (a.step i).diag _
      unfold g
      rw [map_mul, ← mul_assoc _ (ι _) _, inv_mul_cancel_right,
        Step.map_swivel, h.post_succ i, clasp, elbow, Fin.cases_succ,
        Step.chord, ← Step.swivel_diag, map_mul, Step.map_swivel]
      group)
    (by unfold g; exact (inv_mul_cancel_right _ _).symm)
  have he (v) : x.latFrame v * ι (a.clasp G v) = a.post C J v := by
    rw [b]; exact inv_mul_cancel_right _ _
  refine ⟨x, f, c, he, fun r v hv => ?_⟩
  have eq : x.string.lat v = Coset.mk _ (a.post C J v) := by
    rw [← he, Coset.mk_mul_map]
    rfl
  rw [eq, Coset.portion_mk, h.post_on r hv, Coset.mk_mul_map]

end Seams
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
