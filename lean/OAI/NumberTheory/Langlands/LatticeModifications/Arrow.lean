module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vertex

/-!
# Recut on change of frame

Panel changes of frame just get recut. There's also a final change of
frame; the formulas adjust it uniquely to make the modified arrow carry
the recut vertex data to its desired recut target (unless no legs, when
everything stays fixed).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge

variable {n : ℕ} {E A B : Type} [CommRing A] [CommRing B]
  (θ : Equiv.Perm E) (F : A ≃+* A)

lemma Step.wind_edge (s : Step n E) {t : A} (k : ℤ)
    {x y : Gauge n E A} (h : (x,y) ∈ s.edge t) :
    (wind θ F k x, wind θ F k y) ∈ (s.map (θ ^ k)).edge ((F^k) t) := by
  change s.Across _ _ _ at h
  change (s.map (θ ^ k)).Across ((F^k).toRingHom t) (matrix (wind θ F k x)) (matrix (wind θ F k y))
  rw [wind,matrix_shiftMap,matrix_shiftMap]
  constructor
  · rw [← Step.shift_shrink]; exact h.1.map _
  · rw [← Step.map_rev, ← Step.shift_shrink]; exact h.2.map _

namespace Profile

abbrev Flank (P : Profile n E) (A : Type) [CommRing A] :=
  (i : P.Panel) → Gauge (P.size i) (P.Factors i) A × Gauge (P.size i) (P.Factors i) A

abbrev Change (P : Profile n E) (A : Type) [CommRing A] := P.Flank A × Gauge n E A

variable {P : Profile n E}

namespace Flank

def go (f : A →+* B) (a : P.Flank A) : P.Flank B :=
  fun i => (map f (a i).1, map f (a i).2)

def endLeg (h : P.word.length ≠ 0) : P.Leg := ⟨P.word.length-1, by omega⟩

/-- Final incoming change if legs exist, dummy otherwise. -/
def tail : P.Flank A →* Gauge n E A :=
  if h : P.word.length ≠ 0 then
    { toFun := fun a => (a (.inl (endLeg h))).2
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  else 1

lemma tail_go (f : A →+* B) (a : P.Flank A) :
    tail (go f a) = map f (tail a) := by
  unfold tail
  split
  · rfl
  · exact (map_one _).symm

end Flank

namespace Change

def go (f : A →+* B) (a : P.Change A) : P.Change B :=
  (Flank.go f a.1, map f a.2)

def Fit (t : P.Panel → A) (a : P.Change A) : Prop :=
  ∀ i, a.1 i ∈ (P.step i).edge (t i)

namespace Fit

variable {t : P.Panel → A} {a : P.Change A} (h : Fit t a)

def actor (h : Fit t a) : P.Actors t := (fun i => ⟨_,h i⟩,a.2)

def act (h : Fit t a) (x : P.VertexData A) : P.VertexData A :=
  h.actor.act (shiftMap θ F.toRingHom) x

lemma aux_act (x) (i) :
    (h.act θ F x).before (.inr i) = x.before (.inr i) * (a.1 (.inr i)).1⁻¹ :=
  congrArg (· * (a.1 (.inr i)).1⁻¹) (one_mul (x.before _))

lemma last_act_empty (x) (e : P.word.length = 0) :
    (h.act θ F x).last = shiftMap θ F.toRingHom a.2 * x.last * a.2⁻¹ := by
  rw [act, Actors.last_act, show Fin.last _ = 0 by ext;exact e]
  rfl

lemma last_act (x) (e : P.word.length ≠ 0) :
    (h.act θ F x).last = Flank.tail a.1 * x.last * a.2⁻¹ := by
  have E : Fin.last _ = (Flank.endLeg e).succ := by
    ext
    simp [Flank.endLeg]
    omega
  rw [act, Actors.last_act,E,Actors.left_succ,Flank.tail,dite_eq_left e]
  rfl

lemma combined_act (x) (i) :
    (h.act θ F x).combined θ F i =
    wind θ F (wrap i) (a.1 (.inl (rest i))).2 *
    x.combined θ F i * (a.1 (.inl i)).1⁻¹ := by
  rw [VertexData.combined, VertexData.combined, act,
    Actors.before_act, Actors.last_act, Actors.prev]
  simp only [VertexData.carry,wrap]
  split
  next h0 =>
    rw [← rest_start i h0, Actors.left_succ, show i.castSucc = 0 by ext;exact h0,
      Actors.left_zero, wind_one]
    simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left]
    rfl
  next h0 =>
    rw [← rest_other i h0, Actors.left_succ, wind_zero, one_mul, one_mul]
    rfl

end Fit

end Change

namespace Wheel

variable {θ} (r : P.Wheel θ)

/-- Recut inputs. -/
def cut (q : P.Panel → A) : r.dst.Panel → A
  | .inl j => (F ^ r.k (r.e.symm j)) (q (.inl (r.e.symm j)))
  | .inr i => q (.inr i)

lemma cut_leg (q) (i) :
    r.cut F q (.inl (r.e i)) = (F ^ r.k i) (q (.inl i)) := by
  rw [cut,r.e.symm_apply_apply]

lemma cut_aux (q) (i) :
    r.cut F q (.inr i) = q (.inr i) := rfl

lemma cut_symm_leg (q) (i) :
    r.symm.cut F q (.inl i) = (F ^ r.k i).symm (q (.inl (r.e i))) := by
  change (F ^ (-r.k (r.e.symm (r.e i)))) _ = _
  rw [r.e.symm_apply_apply,zpow_neg]
  rfl

lemma cut_left (q) : r.symm.cut F (r.cut F q) = q := by
  funext i
  cases i with
  | inl i => rw [cut_symm_leg,cut_leg,RingEquiv.symm_apply_apply]
  | inr j => rfl

lemma cut_right (q) : r.cut F (r.symm.cut F q) = q := by
  funext j
  cases j with
  | inl j =>
    obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [cut_leg,cut_symm_leg,RingEquiv.apply_symm_apply]
  | inr j => rfl

lemma cut_func (G : B ≃+* B) (f : A → B)
    (hf : ∀ (k : ℤ) t, f ((F^k) t) = (G^k) (f t)) (q) :
    r.cut G (f ∘ q) = f ∘ (r.cut F q) :=
  funext fun
    | .inl _ => (hf _ _).symm
    | .inr _ => rfl

def flank : P.Flank A →* r.dst.Flank A where
  toFun a
    | .inl j =>
      let i := r.e.symm j
      (wind θ F (r.k i) (a (.inl i)).1,
       wind θ F (r.k i) (a (.inl i)).2)
    | .inr j => a (.inr j)
  map_one' := funext fun
    | .inl _ => Prod.ext (map_one (wind ..)) (map_one (wind ..))
    | .inr _ => rfl
  map_mul' a b := funext fun
    | .inl j =>
      let i := r.e.symm j
      Prod.ext (map_mul (wind ..) (a (.inl i)).1 (b (.inl i)).1)
               (map_mul (wind ..) (a (.inl i)).2 (b (.inl i)).2)
    | .inr _ => rfl

lemma flank_leg' (a) (j) :
    r.flank F a (.inl j) =
      (wind θ F (r.k (r.e.symm j)) (a (.inl (r.e.symm j))).1,
       wind θ F (r.k (r.e.symm j)) (a (.inl (r.e.symm j))).2) := rfl

lemma flank_leg (a) (i) :
    r.flank F a (.inl (r.e i)) =
      (wind θ F (r.k i) (a (.inl i)).1,
       wind θ F (r.k i) (a (.inl i)).2) := by
  rw [flank_leg', r.e.symm_apply_apply]

lemma flank_aux (a) (j) : r.flank F a (.inr j) = a (.inr j) := rfl

lemma flank_symm_leg (a) (i) :
    r.symm.flank F a (.inl i) =
      (wind θ F (-r.k i) (a (.inl (r.e i))).1,
       wind θ F (-r.k i) (a (.inl (r.e i))).2) := by
  rw [flank_leg']
  have h : r.symm.k (r.symm.e.symm i) = -r.k i :=
    congrArg (fun x => -r.k x) (r.e.symm_apply_apply i)
  rw [h]
  rfl

lemma flank_left (a) : (r.symm.flank F (r.flank F a) : P.Flank A) = a := by
  funext i
  cases i with
  | inl i => rw [flank_symm_leg,flank_leg]; exact Prod.ext (wind_unwind ..) (wind_unwind ..)
  | inr _ => rfl

lemma flank_right (a) : r.flank F (r.symm.flank F a) = a := by
  funext j
  cases j with
  | inl j =>
    obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [flank_leg,flank_symm_leg]
    exact Prod.ext (unwind_wind ..) (unwind_wind ..)
  | inr _ => rfl

lemma flank_go (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (a) :
    r.flank G (Flank.go f a) = Flank.go f (r.flank F a) :=
  funext fun
    | .inl _ => Prod.ext (map_wind θ F G f hf _ _).symm (map_wind θ F G f hf _ _).symm
    | .inr _ => rfl

open Flank (tail)

/-- Recut an arrow at x. -/
def arrow (x : P.VertexData A) (a : P.Change A) : r.dst.Change A :=
  (r.flank F a.1,
   a.2 * x.last⁻¹ * (tail a.1)⁻¹ * tail (r.flank F a.1) * x.last)

lemma fst_arrow (x a) : (r.arrow F x a).1 = r.flank F a.1 := rfl

lemma snd_arrow (x a) :
    (r.arrow F x a).2 =
      a.2 * x.last⁻¹ * (tail a.1)⁻¹ * tail (r.flank F a.1) * x.last := rfl

lemma snd_arrow_empty (e : P.word.length = 0) (x a) :
    (r.arrow F x a).2 = a.2 := by
  have e' : r.dst.word.length = 0 := r.len.symm.trans e
  simp [snd_arrow,tail,e,e']

lemma fit_arrow {t a} (h : Change.Fit t a) (x) :
    Change.Fit (r.cut F t) (r.arrow F x a) := by
  rintro (j|j)
  · obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [fst_arrow, flank_leg, r.step_eq, cut_leg]
    exact Step.wind_edge θ F _ _ (h (.inl i))
  · exact h (.inr j)

lemma arrow_one (x) : r.arrow F x 1 = 1 := by
  refine Prod.ext (map_one (r.flank F)) ?_
  simp [snd_arrow]

lemma arrow_left (x a) :
    r.symm.arrow F (r.vertex F x) (r.arrow F x a) = a := by
  refine Prod.ext (r.flank_left F _) ?_
  rw [snd_arrow, snd_arrow, fst_arrow, last_vertex, flank_left]
  simp [mul_assoc]

lemma arrow_right (x a) :
    r.arrow F (r.symm.vertex F x) (r.symm.arrow F x a) = a := by
  refine Prod.ext (r.flank_right F _) ?_
  rw [snd_arrow, snd_arrow, fst_arrow, last_vertex, flank_right]
  simp [mul_assoc]

lemma arrow_mul {t b} (hb : Change.Fit t b) (x a) :
    r.arrow F x (a*b) = r.arrow F (hb.act θ F x) a * r.arrow F x b := by
  refine Prod.ext (map_mul (r.flank F) _ _) ?_
  by_cases e : P.word.length = 0
  · simp [snd_arrow_empty F r e]
  simp [snd_arrow,hb.last_act _ _ _ e,mul_assoc]

lemma vertex_act {t a} (h : Change.Fit t a) (x) :
    r.vertex F (h.act θ F x) = (r.fit_arrow F h x).act θ F (r.vertex F x) := by
  apply VertexData.ext_combined θ F
  · funext j
    obtain ⟨i,rfl⟩ := r.e.surjective j
    rw [combined_vertex,h.combined_act,Change.Fit.combined_act,combined_vertex,
      fst_arrow, ← r.e_rest, flank_leg, flank_leg]
    simp only [map_mul,map_inv,← wind_add,r.cocycle]
  · intro j
    rw [before_vertex,h.aux_act,Change.Fit.aux_act]
    rfl
  · rw [last_vertex]
    by_cases e : P.word.length = 0
    · rw [h.last_act_empty _ _ _ e,Change.Fit.last_act_empty _ _ _ _ (r.len.symm.trans e),
        snd_arrow_empty _ _ e,last_vertex]
    · have e' : r.dst.word.length ≠ 0 := fun he => e (r.len.trans he)
      rw [h.last_act _ _ _ e,Change.Fit.last_act _ _ _ _ e',snd_arrow,fst_arrow,last_vertex]
      simp [mul_assoc]

lemma arrow_go (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (x a) :
    r.arrow G (VertexData.map f x) (Change.go f a) =
      Change.go f (r.arrow F x a) := by
  simp [Change.go,arrow,flank_go F r G f hf,Flank.tail_go]

end Wheel
end Profile
end OAI.NumberTheory.Langlands.LatticeModifications
