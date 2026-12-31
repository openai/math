module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilClaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Return

/-!
# Ahead and Return by the claw transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}

open Exchange

abbrev own (r : S.Reading) (i : S.Leg) := r (.inl i)

variable {i j : S.Leg} {s t : Bool} {X : q.Loupe r} {y : q.Pair} {z : S.clock.Osc → ℝ}
  {c h g : ℝ}

lemma shell_claw (hy : y ∈ X.shell z) (le : ∀ k, h ≤ z ⟨.inl i,k⟩) :
    Claw X.center y (own r i) i h :=
  shell_accuracy hy le

lemma shell_aux {j} (hy : y ∈ X.shell z) (le : ∀ k, h ≤ z ⟨.inr j,k⟩) :
    Aux X.center y j h :=
  (aux_iff _).mpr (shell_accuracy hy le).2

lemma mem_shell (hst : Static X.center y)
    (hl : ∀ i k, Claw X.center y (own r i) i (z ⟨.inl i,k⟩))
    (ha : ∀ j k, Aux X.center y j (z ⟨.inr j,k⟩)) :
    y ∈ X.shell z := by
  refine ⟨hst, ?_⟩
  rintro ⟨i|j,k⟩
  · refine hits_all.mpr ?_ k; exact hl i k
  · refine hits_all.mpr ?_ k; exact ⟨.refl .., (aux_iff _).mp (ha j k)⟩

def Portal (q : l.Quake) (r : S.Reading) (s : Bool) : Prop :=
  ∀ i j, q.shape.Adjacent i j → own r (if s then j else i) = s

lemma Portal.first (hs : Portal q r s) (e : Flip q s t i j) : own r i = s := by
  have := flip_ne e
  cases s <;> cases t
  · contradiction
  · exact hs i j e
  · exact hs j i e.symm
  · contradiction

lemma Portal.le (hs : Portal q r s) {d} (hd : (q.profile s).Native p d)
    (hp : Partner q s (own r i) i j) : depart d i ≤ depart d j := by
  rcases hp with e|e
  · exact (flip_ne e (hs.first e).symm).elim
  · exact hd.antitone (Fin.succ_le_succ_iff.mpr (Fin.le_iff_val_le_val.mpr
      (by rw [e.succ]; exact Nat.le_succ _)))

lemma Partner.swap (hp : Partner q s t i j) : Partner q t s i j :=
  hp.elim (fun e => .inr e.symm) fun e => .inl e.symm

lemma terminal (hc : q.Toll c) (hy : y ∈ X.shell z)
    {d} (hd : (q.profile s).Native p d)
    (portal : ∀ i j, Partner q s (own r i) i j → depart d i ≤ depart d j)
    (le : ∀ i, q.outDepth s d i + c ≤ z i) :
    Tags.String.Box (D p) d (X.center.string s) (y.string s) := by
  have claw (i) : Claw X.center y (own r i) i (depart d i + c) :=
    shell_claw hy fun k => le ⟨_,k⟩
  refine (box_iff hd).mpr ⟨hy.1, fun i => (claw i).pass hc fun j hp =>
    ⟨_,(claw j).mono (by gcongr; exact portal i j hp)⟩, fun j => ?_⟩
  exact shell_aux hy fun k => (le_add_of_nonneg_right hc.1).trans (le ⟨_,k⟩)


theorem returns (q : l.Quake) : q.Return where
  of_box := by
    intro c hc r X y z s hs d hd hb le
    obtain ⟨hst,h,ha⟩ := (box_iff hd).mp hb
    refine mem_shell hst ?_ ?_
    · intro i k
      exact ((h i).mono (le ⟨_,k⟩)).pass hc (fun j hp =>
        ⟨_, (h j).mono ((le _).trans (Portal.le hs hd hp.swap))⟩)
    · intro j k
      exact Coset.Close.mono (ha j) (Danti ((le_add_of_nonneg_right hc.1).trans (le _)))

lemma prevails (h : pos (q.arr (own r j)) i < pos (q.arr (own r j)) j) :
    q.shape.prevails r i j := by
  have all (l : List S.Leg) : l.Pairwise (ClockData.Earlier l) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      exact List.pairwise_cons.mpr ⟨fun b hb => .cons_cons a (List.singleton_sublist.mpr hb),
        ih.imp (fun e => List.Sublist.cons a e)⟩
  simpa [pos] using! ((q.arr (own r j)).order_pairwise _).mp (all _) _ _ h

section
variable (hc : q.Toll c) (hg : 0 ≤ g)
  (hz : q.shape.Clear r p (p*c+g) z) (hy : y ∈ X.shell z)

include hc hg hz hy

lemma earlier_claw
    (h : pos (q.arr (own r j)) i < pos (q.arr (own r j)) j) (k) :
    Claw X.center y (own r j) i (z ⟨.inl j,k⟩ + g) := by
  have pc := le_mul_of_one_le_left hc.1 (@pgt p).le
  have base (a) (hlt : pos (q.arr (own r j)) a < pos (q.arr (own r j)) j) :
      Claw X.center y (own r a) a (z ⟨.inl j,k⟩ + g + c) :=
    shell_claw hy fun l => by linarith [hz.leg (prevails hlt) l k]
  refine (base i h).pass hc fun a hp => ⟨_,base a ?_⟩
  rcases hp with e|e
  · have hle : (pos (q.arr (own r j)) a).val ≤ (pos (q.arr (own r j)) j).val := by
      rw [e.succ]; exact h
    refine lt_of_le_of_ne hle ?_
    intro he
    have : a = j := (q.arr _).legEquiv.symm.injective he
    subst a
    have h' : pos (q.arr (own r i)) j < pos (q.arr (own r i)) i := by
      rw [Fin.lt_def, e.symm.succ]; exact Nat.lt_succ_self _
    linarith [hc.1, hz.leg (prevails h) (start i) k, hz.leg (prevails h') k (start i)]
  · rw [Fin.lt_def, e.succ] at h
    exact Nat.lt_of_succ_lt h


omit hy in
lemma positive (i) : 0 < z i :=
  (add_nonneg (mul_nonneg (zero_lt_one.trans pgt).le hc.1) hg).trans_lt (hz.pos i)

lemma predecessor (i : S.clock.Osc) : Input r X.center y i.1 (z i + g) := by
  rcases i with ⟨j|a,k⟩
  swap; · exact .refl ..
  let s := own r j
  let h := z ⟨.inl j,k⟩ + g
  change Coset.Close (D p h) (here X.center s (src (q.arr s) j)) (here y s (src (q.arr s) j))
  rcases vertex_cases (src (q.arr s) j) with e | ⟨i,e⟩
  · rw [e]
    rcases last_or_static hy.1 s with e|⟨i,e⟩
    · rw [e]; rfl
    have hp := zero_lt_one.trans (@pgt p)
    rw [← mul_div_cancel₀ h hp.ne']
    have d : 0 < h/p := div_pos (add_pos_of_pos_of_nonneg (positive hc hg hz _) hg) hp
    apply wrap d
    rw [e]
    have base (a) : Claw X.center y (own r a) a (h/p+c) :=
      shell_claw hy fun l => by
        rw [← le_sub_iff_add_le, div_le_iff₀ hp]
        dsimp [h]
        linarith [hz.cut a j l k]
    exact ((base i).pass hc fun a _ => ⟨_,base a⟩).2
  · rw [e]
    have lt : pos (q.arr s) i < pos (q.arr s) j :=
      Nat.succ_le_iff.mp (congrArg Fin.val e).ge
    exact (earlier_claw hc hg hz hy lt k).2

end

theorem ahead (q : l.Quake) : q.Ahead where
  ahead := by
    intro c hc r X y z g hg hz hy i
    obtain ⟨a,f,h⟩ := exists_scribe hy (fun _ => positive hc hg hz _)
      (add_pos_of_pos_of_nonneg (positive hc hg hz _) hg) (predecessor hc hg hz hy i)
    exact ⟨a,h.writes⟩
  owned := by
    intro _ _ _ _ hy _ _ _ hz
    exact (shell_accuracy hy hz).2
  coarse := by
    intro c hc r X y z _ hy s t ht le
    exact terminal hc hy (Profile.Native.const pgt.le ht) (fun _ _ _ => le_rfl) le
  terminal := by
    intro c hc r X y z hy s hs d hd le
    exact terminal hc hy hd (fun _ _ => Portal.le hs hd) le
  native := by
    intro s X y d hd
    rw [box_iff hd]
    exact ⟨fun hy => ⟨hy.1, fun _ => shell_claw hy (fun _ => le_rfl),
        fun _ => shell_aux hy fun _ => le_rfl⟩,
      fun ⟨hs,h,ha⟩ => mem_shell hs (fun i _ => h i) (fun j _ => ha j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
