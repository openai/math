module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilKick

/-!
# Applying the kick

In the auxiliary case only that auxiliary lattice moves. For a leg,
move all vertices after that leg (on both sides) and correct for
closure. Band bounds ensure that every pivot estimate is maintained.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}


open Exchange

variable {A : Arena p} {P : Set A.Point}
variable {B : Band q r} {X : q.Loupe r} {y : q.Pair} {Z : Piece q A}
  {a : Recipe q r A} {x : unitBall A.B}


def changeAt (B : Band q r) (a : Recipe q r A) (i : S.clock.Osc) (x : unitBall A.B) :
    Recipe q r A := by
  classical
  exact Function.update a i.1 (a i.1 + bump B i x)

def Moves (B : Band q r) (X : q.Loupe r) (y : q.Pair) (P : Set A.Point)
    (a : Recipe q r A) (i : S.clock.Osc) (x : unitBall A.B) :=
  Attained B X y P a → Attained B X y P (changeAt B a i x)

variable {Z' : Piece q A} {j : S.clock.Panel} {b : (q.shape.mark r j).UpperIdx → A0 A}

lemma Coated.same (h : Coated B X Z j b) (e : Z'.pre r j = Z.pre r j)
    (e' : Z'.out r j = Z.out r j) : Coated B X Z' j b := by
  rwa [Coated,e,e']

lemma Coated.move (h : Coated B X Z j b) {w : q.shape.InkFrame r j (AF A)} {t} (hw : Mild P t w)
    (le : ∀ k, B.hi ⟨j,k⟩ ≤ t)
    (e : Z'.pre r j = w • Z.pre r j)
    (e' : Z'.out r j = w • Z.out r j) : Coated B X Z' j b := by
  rw [Coated,e,e']
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨_,hf.act w,fun k => hw.anchor (le k) (hg k)⟩

abbrev act {n : ℕ} {E : Type} (g : Gauge n E (AF A)) (L : Coset n E (A0 A) (AF A)) := g • L


lemma auxKick (j k) (hx : ∀ w ∈ P, w.eval x = 0) :
    Moves B X y P a ⟨.inr j,k⟩ x := by
  classical
  rintro ⟨Z,ht,h⟩
  obtain ⟨g,hg⟩ := kick (a := a) ⟨.inr j,k⟩ (h _) hx
  let u : ∀ i, q.shape.InkFrame r (.inr i) (AF A) :=
    Function.update (fun _ => 1) j g
  have own : u j = g := Function.update_self ..
  have other (i) (hne : i ≠ j) : u i = 1 := Function.update_of_ne hne ..

  have fixes (i) : u i • Coset.mk (A0 A) (1 : q.shape.InkFrame r (.inr i) (AF A)) = Coset.mk (A0 A) (1 : q.shape.InkFrame r (.inr i) (AF A)) := by
    by_cases he : i = j
    · subst i; rw [own]; exact hg.fixes
    · rw [other _ he,one_smul]
  have mild (i) : Mild P B.v (u i) := by
    by_cases he : i = j
    · subst i; rw [own]; exact hg.mild.mono (B.lag_ge _)
    · rw [other _ he]; exact mild_one ..

  let Z' : Piece q A := {
    w s := {
      Z.w s with
      aux := fun i => act (u i) ((Z.w s).aux i)
      auxMod := fun i => by
        exact (fixes i) ▸ act_modifies ((Z.w s).auxMod i) (u i)
    }
    meet := Z.meet
    aux := fun s t i => congrArg (act (u i)) (Z.aux s t i)
  }
  have out (i) : Z'.out r (.inr i) = u i • Z.out r (.inr i) := rfl

  refine ⟨Z', fun I hI s =>
    ⟨(ht hI s).lat,

     fun i => ((ht hI s).aux i).trans ((mild i).close hI _)⟩, fun m => ?_⟩
  by_cases hm : m = .inr j
  · subst m
    rw [Coated,out,own, changeAt, Function.update_self]
    exact hg.success
  · rw [changeAt,Function.update_of_ne hm]
    cases m with
    | inl i => exact (h _).same rfl rfl
    | inr i =>
      exact (h _).same rfl (by rw [out,other i (fun e => hm (congrArg Sum.inr e)),one_smul])


/-- Action on a suffix, followed by global correction. -/
def arm (q : l.Quake) (i : S.Leg) (f g : Gauge S.n S.Emb (AF A)) (s : Bool)
    (j : (q.profile s).Vertex) :=
  if (pos (q.arr s) i).val < j.val then f*g else f

lemma arm_eq {s} (i) (f g : Gauge S.n S.Emb (AF A)) {j : (q.profile s).Leg}
    (hne : pos (q.arr s) i ≠ j) :
    arm q i f g s j.castSucc = arm q i f g s j.succ := by
  have h : (pos (q.arr s) i).val ≠ j.val := fun e => hne (Fin.ext e)
  simp [arm, le_iff_lt_or_eq, h]

lemma suffix (Z : Piece q A) (i : S.Leg) (f g : Gauge S.n S.Emb (AF A))
    (hg : ∀ s, g • Z.input s i = Z.input s i)
    (hf : ∀ s, (q.arenaTags A s).F (f*g) = f) :
    ∃ Z' : Piece q A,
      (∀ s j, (Z'.w s).lat j = arm q i f g s j • (Z.w s).lat j) ∧
      (∀ s j, (Z'.w s).aux j = (Z.w s).aux j) := by
  refine ⟨{
    w s := {
      Z.w s with
      lat j := arm q i f g s j • (Z.w s).lat j
      start := ?_
      leg := ?_
    }
    meet := ?_
    aux := Z.aux
  },fun _ _ => rfl,fun _ _ => rfl⟩
  · rw [(Z.w s).start, Tags.twist_smul]
    simp [arm,hf]

  · intro j
    by_cases e : pos (q.arr s) i = j
    · subst j
      have h : (f*g) • Z.input s i = f • Z.input s i := by rw [mul_smul,hg]
      unfold Piece.input src at h
      simpa [arm,h] using act_modifies ((Z.w s).leg (pos _ i)) (f*g)
    · rw [arm_eq _ _ _ e]
      exact act_modifies ((Z.w s).leg j) _
  · intro s t k m e
    dsimp only
    rw [Z.meet e]
    simp [arm,meets_iff.mp e i]

lemma legTurn (i k) (hx : ∀ w ∈ P, w.eval x = 0) :
    Moves B X y P a ⟨.inl i,k⟩ x := by
  classical
  rintro ⟨Z,ht,h⟩
  obtain ⟨g,hg,hfix⟩ := legKick (a := a) i k (h _) hx
  have posLag := B.flat.trans_le (B.lag_ge ⟨.inl i,k⟩)
  have le := le_mul_of_one_le_left posLag.le (@pgt p).le
  obtain ⟨f,hf,hclose⟩ := cool q posLag hg.mild
  have prod := (hf.mono le).mul hg.mild
  obtain ⟨Z',lat,aux⟩ := suffix Z i f g hfix hclose

  let before (j) := arm q i f g (own r j) (src (q.arr (own r j)) j)
  let after (j) := arm q i f g (own r j) (dst (q.arr (own r j)) j)
  have pre (j) : Z'.pre r (.inl j) = act (before j) (Z.pre r (.inl j)) := lat _ _
  have out (j) : Z'.out r (.inl j) = act (after j) (Z.out r (.inl j)) := lat _ _

  refine ⟨Z', ?_, fun m => ?_⟩
  · intro I hI s
    refine (ht hI s).trans ⟨fun j => ?_, fun j => by rw [aux]⟩
    rw [lat]
    unfold arm
    split
    · exact (prod.mono (B.lag_ge _)).close hI _
    · exact ((hf.mono le).mono (B.lag_ge _)).close hI _

  · by_cases hm : m = .inl i
    · subst m
      have e : before i = f := by simp [before,arm,src]
      have e' : after i = f*g := by simp [after,arm,dst]
      obtain ⟨u,pu,cu⟩ := hg.success
      rw [changeAt,Function.update_self,Coated,pre,out,e,e']
      unfold act
      erw [mul_smul]
      exact ⟨_,pu.act f,fun _ => hf.anchor (B.cut ..) (cu _)⟩

    rw [changeAt,Function.update_of_ne hm]
    cases m with
    | inr j => exact (h _).same rfl (aux _ _)
    | inl j =>
      have ee : before j = after j :=
        arm_eq i f g (fun e => hm (congrArg Sum.inl ((q.arr _).legEquiv.symm.injective e.symm)))
      have hp := pre j
      have ho := out j
      rw [← ee] at ho
      unfold before arm at hp ho
      split at hp
      · next hij =>
          rw [ite_eq_left hij] at ho
          exact (h _).move prod (fun _ => B.earlier (prevails hij) _ _) hp ho
      · next hij =>
          rw [ite_eq_right hij] at ho
          exact (h _).move hf (fun _ => B.cut ..) hp ho


lemma changeAt_self (i : S.clock.Osc) :
    changeAt B a i x i.1 (Coord q r i) = a i.1 (Coord q r i) + dose B i x := by
  simp [changeAt,bump,spot]

lemma changeAt_other {i j : S.clock.Osc} (hne : j ≠ i) :
    changeAt B a i x j.1 (Coord q r j) = a j.1 (Coord q r j) := by
  by_cases h : j.1 = i.1
  · rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    cases h
    have : l ≠ k := by rintro rfl; contradiction
    simp [changeAt,bump,spot,Coord,this]
  · rw [changeAt,Function.update_of_ne h]

lemma turn (i) (hx : ∀ w ∈ P, w.eval x = 0) : Moves B X y P a i x := by
  rcases i with ⟨_|_,_⟩
  · exact legTurn _ _ hx
  · exact auxKick _ _ hx

theorem swing {u} (hu : u < B.v) : Swing B X u := by
  classical
  apply finish_fire hu
  intro A P y M δ hx
  have run (s : Finset S.clock.Osc) : ∃ a, Attained B X y P a ∧ ∀ i : S.clock.Osc,
      a i.1 (Coord q r i) = initial M A i.1 (Coord q r i) +
        if i ∈ s then dose B i (δ i) else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,begin_fire M P,fun _ => by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a,h,ha⟩ := ih

      refine ⟨_, turn i (fun w hw => hx w hw i) h, fun j => ?_⟩
      by_cases e : j = i
      · subst j; rw [changeAt_self,ha i]; simp [hi]
      · rw [changeAt_other e,ha j]; simp [e]
  let := Fintype.ofFinite S.clock.Osc
  simpa using run Finset.univ

theorem axis (q : l.Quake) : q.Axis where
  toAhead := ahead q
  cover := by
    intro c m u hc hu hm r X z hz
    obtain ⟨B,hv,flat,h⟩ := Band.find hc hu hm hz
    obtain ⟨W,e,lo,hi,chart⟩ := window (X := X) (swing flat) hv
    exact ⟨W,e,fun i => by rw [lo,hi]; exact h i, chart⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
