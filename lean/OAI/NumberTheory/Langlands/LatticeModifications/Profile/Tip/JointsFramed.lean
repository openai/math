module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsTrip
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel

/-!
# Framing a joined pair of matrices

Over an arbitrary algebra pair where tags become units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange
open Tags.Framed

variable {n : ℕ} {E : Type} {P : Profile n E}
  {t : P.Tip} {a : TipData n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {C : Tags P A R} {D : Tags t.dst A R}

local notation "ι" => algebraMap A R

lemma Joins.framed {x : C.Framed} {v} (J : t.Joins C.tag x.data v)
    (eq : ∀ k, C.z k = D.z (t.panel k)) (F : C.F = D.F) :
    ∃ y : D.Framed, y.data = v ∧ x.close = y.close := by
  have e : C.trip x.data = D.trip v := (J.map ι fun _ => rfl).trip eq
  exact ⟨⟨v,x.close,by rw [← e, ← F]; exact x.lang⟩,rfl,rfl⟩

variable {x : C.Framed} {y : D.Framed}
  (J : t.Joins C.tag x.data y.data)
  (eq : ∀ k, C.z k = D.z (t.panel k)) (F : C.F = D.F)
  (close : x.close = y.close)
include J eq F close

lemma Joins.latFrame (j : P.Vertex) (k : t.Keeps j) :
    (t.Wind j → x.latFrame j = y.latFrame (t.vertex j)) ∧
    (t.Cool j → x.latFrame j * Gauge.map ι (x.data.beam j) =
      y.latFrame (t.vertex j) * Gauge.map ι (y.data.beam (t.vertex j))) := by
  obtain ⟨e,g⟩ := (J.map ι fun _ => rfl).travel eq j k

  unfold Tags.Framed.latFrame
  rw [F,close]
  refine ⟨fun h => by rw [e h], fun h => ?_⟩
  rw [mul_assoc,mul_assoc, ← VertexData.beam_map, ← VertexData.beam_map,g h]

lemma Joins.tied : t.Tied x.string y.string := by
  constructor
  · intro j k
    obtain ⟨e,g⟩ := J.latFrame eq F close j k
    rw [string_lat,string_lat]
    by_cases w : t.Wind j
    · rw [e w]
    · unfold Wind at w
      push Not at w
      obtain ⟨a,h,p⟩ := w
      have c : t.Cool j := by simp [Cool,h,p]
      simpa only [Coset.mk_mul_map] using congrArg (Coset.mk A) (g c)
  · funext i
    rw [string_aux,string_aux,auxFrame_eq,auxFrame_eq,J.aux,eq]
    rfl

lemma Joins.positions (h : t.info = some a) :
    let i := t.fst h
    let j := t.snd h
    let d := t.square h x.data y.data
    let X := a.x.diag (C.z (.inl i))
    let Y := a.y.diag (C.z (.inl j))
    ∃ f, Coset.mk A f = x.string.lat i.castSucc ∧
      Coset.mk A (f * X) = x.string.lat i.succ ∧
      Coset.mk A (f * X * Gauge.map ι d.g * Y) = x.string.lat j.succ ∧
      Coset.mk A (f * Gauge.map ι d.a * Y) = y.string.lat (t.vertex i.succ) := by
  intro i j d X Y
  let I := t.symm.fst (t.symm_some h)

  let f := x.latFrame i.castSucc * Gauge.map ι (x.data.before (.inl i))
  have fst : P.step (.inl i) = a.x := t.word_fst h
  have snd : P.step (.inl j) = a.y := t.word_snd h
  have fst' : t.dst.step (.inl I) = a.y := t.symm.word_fst _
  have ej : C.z (.inl j) = D.z (.inl I) :=
    (eq _).trans (congrArg (fun k => D.z (.inl k)) (t.leg_snd h))
  have fm : f * X = x.latFrame i.succ := by rw [latFrame_succ,fst]
  simp only [string_lat]
  refine ⟨f,Coset.mk_mul_map .., congrArg _ fm,?_,?_⟩
  · rw [fm, x.latFrame_succ j, snd]
    rfl
  · have fe := (J.latFrame eq F close i.castSucc
      ((t.keeps_some h _).mpr (Nat.ne_of_lt (Nat.lt_succ_self _)))).1 (wind_left h)
    have fa : f * Gauge.map ι d.a =
        y.latFrame I.castSucc * Gauge.map ι (y.data.before (.inl I)) := by
      dsimp only [f,d,square]
      rw [fe,mul_assoc,← map_mul,mul_inv_cancel_left]
      rfl
    rw [fa, show t.vertex i.succ = I.succ from rfl,y.latFrame_succ I,fst',← ej]

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
