module
-- OAI.NumberTheory.EllipticRank changes: flash shift depends only on registry within each tile.
public import OAI.NumberTheory.RankCircuits.Glaze.Subgrid
public import OAI.NumberTheory.RankCircuits.Harp.Harp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real EC Spectral Classical Igneous

private lemma rail_equiv {I G : Type} [AddCommGroup G] (a : G → Equiv.Perm I)
    (hz : a 0 = 1) (ha : ∀ x y, a (x+y) = a x * a y)
    (hf : ∀ i x y, a x i = a y i → x = y) [Finite I] :
    ∃ (C : Type) (_ : Finite C) (s : C × G ≃ I), ∀ c x y,
      a (y-x) (s (c,y)) = s (c,x) := by
  let t : Setoid I :=
    { r := fun i j => ∃ x, a x i = j
      iseqv := {
        refl := fun i => ⟨0,by simp [hz]⟩
        symm := by
          rintro i _ ⟨x,rfl⟩
          exact ⟨-x, by rw [← Equiv.Perm.mul_apply, ← ha]; simp [hz]⟩
        trans := by
          rintro i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
          exact ⟨y+x,by rw [ha]; rfl⟩ } }
  let f := fun w : Quotient t × G => a (-w.2) w.1.out
  have q (c : Quotient t) x : Quotient.mk t (f (c,x)) = c :=
    ((Quotient.sound (show t.r c.out (f (c,x)) from ⟨_,rfl⟩)).symm.trans (Quotient.out_eq c))
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨c,x⟩ ⟨d,y⟩ e
      have r : c = d := by rw [← q c x, e, q]
      subst d
      exact Prod.ext rfl (neg_inj.mp (hf _ _ _ e))
    · intro i
      obtain ⟨x,e⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk t i))
      exact ⟨(_, -x), by dsimp [f]; simpa using e⟩
  refine ⟨_,inferInstanceAs (Finite (Quotient t)),Equiv.ofBijective f hb,fun c x y => ?_⟩
  change a (y-x) (a (-y) c.out) = a (-x) c.out
  rw [← Equiv.Perm.mul_apply,←ha,show y-x+-y = -x by abel]

variable {E : Env} {r : Rack} {J : Job E}

/-- Axis stroke. -/
def tap (i : r.Axis) (z : Grid J.d) : r.Registry J := fun j => if j = i then z else 0

def nudge (i : r.Axis) (z : Grid J.d) : Equiv.Perm (r.Actor J) :=
  Rack.actorShift (fun _ => tap i z)

private lemma pitch_one (p : r.Registry J) (i : r.Axis) (z : Grid J.d) :
    r.pitch J p (tap i z) = J.bow (p i) z := by
  rw [Rack.pitch,Bichar.pi_apply,Finset.prod_eq_single i]
  · simp [tap]
  · intro j _ jn; simp [tap,jn]
  · simp

variable {m c : ℕ} [NeZero m]

/-- Spectral action of one test at scale c (before powering). -/
def reed (c : ℕ) (i : r.Axis) (f : Grid J.d → J.K) : r.Stage J :=
  Rack.play (fun p => f (c • p.2 i))

private lemma reed_row [DecidableEq (r.Actor J)] (e : J.d = m*c) (h : m ∣ J.d)
    (i : r.Axis) (f : Grid J.d → J.K) (a b : r.Actor J) :
    reed c i f a b = ∑ z : Grid m, if a = nudge i (Grid.inc h z) b then
      kern (subBow h) (fun p => f (Grid.inc h p)) z else 0 := by
  rw [reed, Rack.play_eq,
    Shift.row_affine (s := r.strum J) (r.pitch_perfect J) (subBow_perfect h)
      (fun p => compressGrid e (p i)) (fun z => tap i (Grid.inc h z)) (fun _ => 1)
      (fun p z => by rw [pitch_one,subBow_compress,one_mul])
      (v := fun x => f (Grid.inc h x))
      (fun x => congrArg f (Subtype.ext (by rfl)))]
  simp only [mul_one]; rfl

private lemma reed_tile {C : Type} (s : C × Grid m ≃ r.Actor J)
    (e : J.d = m*c) (h : m ∣ J.d)
    (i : r.Axis) (f : Grid J.d → J.K) (g : Arch J.K)
    (hs : ∀ j x y, nudge i (Grid.inc h (y-x)) (s (j,y)) = s (j,x)) :
    (reed c i f).map g = tile s (fun _ => beam h g (fun p => f (Grid.inc h p))) := by
  have eq j k x y z : s (j,x) = nudge i (Grid.inc h z) (s (k,y)) ↔ j = k ∧ z = y-x := by
    have step := hs k (y-z) y
    rw [sub_sub_cancel] at step
    rw [step,s.injective.eq_iff,Prod.mk.injEq]
    exact and_congr_right fun _ => ⟨fun e => by rw [e,sub_sub_cancel], fun e => by rw [e,sub_sub_cancel]⟩
  apply tile_of
  · intro j k x y ne
    rw [Matrix.map_apply, reed_row e h]
    simp [eq,ne]
  · intro j x y
    rw [Matrix.map_apply, reed_row e h]
    simp [eq,beam]

omit [NeZero m] in
private lemma nudge_rail (i : r.Axis) (h : m ∣ J.d) :
    ∃ (C : Type) (_ : Finite C) (s : C × Grid m ≃ r.Actor J),
      (∀ j x y, nudge i (Grid.inc h (y-x)) (s (j,y)) = s (j,x)) ∧
      (∀ ρ, ∃ x, ∀ a, a.2.1 = ρ → (s.symm a).2 = x) := by
  obtain ⟨C,hC,s,hs⟩ := rail_equiv (fun z => Equiv.addLeft (tap i (Grid.inc h z)))
    (by
      apply Equiv.ext; intro ρ; funext k
      simp [tap])
    (by
      intro x y; apply Equiv.ext; intro ρ; funext k
      by_cases e : k = i <;> simp [tap,e,add_assoc])
    (by
      intro ρ x y hxy
      have e : Grid.inc h x = Grid.inc h y := by
        simpa [tap] using congrFun hxy i
      exact Subtype.ext (congrArg (fun p : Grid J.d => (p:Pt)) e))
  let t : (r.Tile × C × r.Pod J) × Grid m ≃ r.Actor J := {
    toFun := fun ((b,j,p),x) => (b,s (j,x),p)
    invFun := fun (b,ρ,p) => ((b,(s.symm ρ).1,p),(s.symm ρ).2)
    left_inv := by rintro ⟨⟨b,j,p⟩,x⟩; simp
    right_inv := by rintro ⟨b,ρ,p⟩; simp
  }
  refine ⟨_, inferInstanceAs (Finite (r.Tile × C × r.Pod J)), t, ?_, ?_⟩
  · rintro ⟨b,j,p⟩ x y
    exact Prod.ext rfl (Prod.ext (hs ..) rfl)
  · intro ρ; refine ⟨(s.symm ρ).2,?_⟩
    rintro a rfl; rfl

private lemma representative {I B : Type} (f : I → B) :
    ∃ p : I → I, (∀ i, f i = f (p i)) ∧ ∀ i j, f i = f j → p i = p j := by
  obtain w | w := isEmpty_or_nonempty I
  · exact ⟨id,fun _ => rfl,fun i => isEmptyElim i⟩
  exact ⟨fun i => Function.invFun f (f i),fun i =>
    (Function.invFun_eq (show ∃ j, f j = f i from ⟨_,rfl⟩)).symm,
    fun i j h => congrArg _ h⟩

theorem freeze_reed (e : J.d = m*c) (h : m ∣ J.d)
    (i : r.Axis) (f : Grid J.d → J.K) (g : Arch J.K)
    {N d : ℕ} (np : 100 ≤ N) (gap : 2*(E.Cgeo:ℝ)^3 < N)
    (loc : E.T.Localizes d (fun p => J.incl (f (Grid.inc h p)))) (dlo : d ≤ 4)
    {u : ℝ} (up : 1 ≤ u) (size : (m:ℝ)^2 ≤ exp u)
    (bd : ∀ p, ‖g (f p)‖ ≤ exp u)
    (k : ℕ) (klo : k ≤ N) (tiny : 4*(k+1)*(u+u) ≤ (N:ℝ)^2) :
    ∃ F : r.Actor J → r.Actor J,
      (∀ ρ, ∃ z : Grid J.d, (∀ a, a.2.1 = ρ → nudge i z a = F a) ∧
          J.d * ‖E.auto (J.arch g) z‖ ≤ c * (N:ℝ)^8) ∧
      Lantern (20*(k+1)*(u+u)) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
        (fun a b => F a = F b)
        ((reed c i (fun p => f p ^ k)).map g) := by
  obtain ⟨C,hC,s,hs,ht⟩ := nudge_rail i h
  obtain ⟨P,p1,p2⟩ := representative (square (m := m) N (E.auto (J.arch g)))
  let F := fun a => s ((s.symm a).1,P (s.symm a).2)
  have fs j x : F (s (j,x)) = s (j,P x) := by simp [F]
  refine ⟨F, ?_, ?_⟩
  · intro ρ
    obtain ⟨x,ha⟩ := ht ρ
    refine ⟨Grid.inc h (x - P x),?_,?_⟩
    · intro a e
      obtain ⟨⟨j,y⟩,rfl⟩ := s.surjective a
      have hy : y = x := by simpa using ha _ e
      rw [hy,fs]; exact hs ..
    rw [Grid.coe_inc, AddSubgroup.coe_sub, map_sub, ← dist_eq_norm,
      congrArg (Nat.cast (R := ℝ)) e, Nat.cast_mul, mul_comm (m:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (square_span (by omega) (p1 x).symm) (by positivity)
  let := Fintype.ofFinite (r.Actor J)
  have pk : reed c i (fun p => f p ^ k) = reed c i f ^ k := by
    rw [reed, reed]
    rw [show (fun p : r.ToneSpace J => f (c • p.2 i) ^ k) =
      (fun p : r.ToneSpace J => f (c • p.2 i)) ^ k by funext; rw [Pi.pow_apply]]
    rw [← Rack.soundboard_mat, map_pow, Rack.soundboard_mat]
  rw [pk, Matrix.map_pow, reed_tile s e h i f g hs, tile_pow]
  apply lantern_tile; intro j
  refine (beam_lantern h g _ np gap loc dlo up size (fun p => bd _) k klo tiny).widen ?_
  intro x y same; rw [fs,fs,p2 _ _ same]

end OAI.NumberTheory.RankCircuits.Glaze
