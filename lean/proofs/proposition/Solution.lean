import Target

open Finset CaldwellPathTree

def UniformRow (n a : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ r, 2 ^ r ∣ f r ∧ (n < a + r → f r = 0)

def Transfer (n : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ r, (g (r + 1) : ℚ) =
    ∑ i ∈ range (n + 1), (2 / 2 ^ i : ℚ) * f (r + i)

variable {n a : ℕ} {f g : ℕ → ℕ}

theorem Transfer.add {f' g' : ℕ → ℕ} (h : Transfer n f g) (k : Transfer n f' g') :
    Transfer n (fun r => f r + f' r) (fun r => g r + g' r) := by
  intro r
  simp only [Nat.cast_add, h r, k r, mul_add, sum_add_distrib]

theorem emptyTransfer (n : ℕ) : Transfer n (fun _ => 0) (fun _ => 0) := by
  intro r
  simp

theorem Transfer.preserve (h : Transfer n f g) (u : UniformRow n a f)
    (hz : n + 1 < a → g 0 = 0) : UniformRow (n + 1) a g := by
  intro r
  cases r with
  | zero => simpa using hz
  | succ r =>
    constructor
    · refine ⟨∑ i ∈ range (n + 1), f (r + i) / 2 ^ (r + i), ?_⟩
      rw [Finset.mul_sum]
      apply (Nat.cast_injective (R := ℚ))
      rw [h r, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul, Nat.cast_div (u (r + i)).1 (by push_cast; positivity : ((↑(2 ^ (r + i) : ℕ)) : ℚ) ≠ 0)]
      push_cast
      rw [pow_add, pow_succ]
      field_simp
      rw [pow_add]
      ring
    · intro hr
      apply (Nat.cast_injective (R := ℚ))
      rw [h r, Nat.cast_zero]
      exact sum_eq_zero fun i _ => by rw [(u (r + i)).2 (by omega), Nat.cast_zero, mul_zero]

noncomputable def row (n : ℕ) (t : CaldwellPathTree) (r : ℕ) := caldwellPaths t r n

noncomputable def total (n v : ℕ) (t : CaldwellPathTree) (r : ℕ) :=
  caldwellPathsFrom t r v n

def Valid (n : ℕ) (t : CaldwellPathTree) : Prop :=
  CaldwellPathTree.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (fun b cs h => b ≤ n ∧ UniformRow n b (row n (.node b cs)) ∧ h)
    True (fun _ _ p q => p ∧ q) t

theorem valid_node (n b : ℕ) (cs : List CaldwellPathTree) :
    Valid n (.node b cs) ↔ b ≤ n ∧ UniformRow n b (row n (.node b cs)) ∧
      ∀ c ∈ cs, Valid n c := by
  have e : (CaldwellPathTree.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
      (fun a ts h => a ≤ n ∧ UniformRow n a (row n (.node a ts)) ∧ h)
      True (fun _ _ p q => p ∧ q) cs) ↔ ∀ c ∈ cs, Valid n c := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.forall_mem_cons]
      exact and_congr Iff.rfl ih
  exact and_congr Iff.rfl (and_congr Iff.rfl e)

noncomputable def bonus (n : ℕ) (t : CaldwellPathTree) :=
  ∑ i ∈ range (n + 1), row n t i * 2 / 2 ^ i

theorem grow_node (n b : ℕ) (cs : List CaldwellPathTree) :
    caldwellGrow n (.node b cs) =
      .node b (cs.map (caldwellGrow n) ++
        List.replicate (bonus n (.node b cs)) (.node (n + 1) [])) := by
  have e : CaldwellPathTree.rec_1 (motive_1 := fun _ => CaldwellPathTree)
      (motive_2 := fun _ => List CaldwellPathTree)
      (fun a ts gs => .node a (gs ++ List.replicate (bonus n (.node a ts)) (.node (n + 1) [])))
      [] (fun _ _ x xs => x :: xs) cs = cs.map (caldwellGrow n) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (List.cons (caldwellGrow n c)) ih
  exact congrArg (fun xs => node b (xs ++
    List.replicate (bonus n (.node b cs)) (.node (n + 1) []))) e

theorem total_node (n v b r : ℕ) (cs : List CaldwellPathTree) :
    total n v (.node b cs) r = (if b = v then row n (.node b cs) r else 0) +
      (cs.map fun c => total n v c r).sum := by
  have e : CaldwellPathTree.rec_1 (motive_1 := fun _ => ℕ) (motive_2 := fun _ => List ℕ)
      (fun a ts ps => (if a = v then row n (.node a ts) r else 0) + ps.sum)
      [] (fun _ _ x xs => x :: xs) cs = cs.map fun c => total n v c r := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (List.cons (total n v c r)) ih
  exact congrArg (fun xs : List ℕ =>
    (if b = v then row n (.node b cs) r else 0) + xs.sum) e

theorem Transfer.list (cs : List CaldwellPathTree) (F G : CaldwellPathTree → ℕ → ℕ)
    (h : ∀ c ∈ cs, Transfer n (F c) (G c)) :
    Transfer n (fun r => (cs.map fun c => F c r).sum)
      (fun r => (cs.map fun c => G c r).sum) := by
  induction cs with
  | nil => exact emptyTransfer n
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    simpa only [List.map_cons, List.sum_cons] using h.1.add (ih h.2)

theorem leaf_valid (n : ℕ) : Valid n (.node n []) := by
  rw [valid_node]
  refine ⟨le_rfl, ?_, by simp⟩
  intro r
  cases r <;> simp [row, caldwellPaths]

theorem grown_zero (t : CaldwellPathTree) (h : Valid n t) :
    row (n + 1) (caldwellGrow n t) 0 = 0 := by
  cases t with
  | node b cs =>
    have hb := ((valid_node ..).mp h).1
    rw [grow_node]
    simp [row, caldwellPaths, show b ≠ n + 1 by omega]

theorem root_step (b : ℕ) (cs : List CaldwellPathTree)
    (u : UniformRow n b (row n (.node b cs)))
    (hc : ∀ c ∈ cs, Valid n c)
    (ih : ∀ c ∈ cs, Transfer n (row n c) (row (n + 1) (caldwellGrow n c))) :
    Transfer n (row n (.node b cs)) (row (n + 1) (caldwellGrow n (.node b cs))) := by
  intro r
  rw [grow_node]
  cases r with
  | zero =>
    have old : (cs.map fun c => row (n + 1) (caldwellGrow n c) 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact grown_zero d (hc d hd)
    unfold row at old ⊢
    simp [Function.comp_def, old, List.sum_replicate, bonus, caldwellPaths]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_div (dvd_mul_of_dvd_left (u i).1 2)
      (by push_cast; positivity : (↑(2 ^ i : ℕ) : ℚ) ≠ 0)]
    unfold row
    push_cast
    ring
  | succ r =>
    have e := Transfer.list cs (row n) (fun c => row (n + 1) (caldwellGrow n c)) ih r
    simpa [row, caldwellPaths, Function.comp_def, Nat.succ_add] using e

theorem tree_induction (P : CaldwellPathTree → Prop)
    (step : ∀ b cs, (∀ c ∈ cs, P c) → P (.node b cs)) (t : CaldwellPathTree) : P t := by
  refine CaldwellPathTree.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c)
    step (by simp) ?_ t
  intro c cs hc hcs
  exact List.forall_mem_cons.mpr ⟨hc, hcs⟩

theorem grow_step (n : ℕ) (t : CaldwellPathTree) (h : Valid n t) :
    Valid (n + 1) (caldwellGrow n t) ∧
      Transfer n (row n t) (row (n + 1) (caldwellGrow n t)) := by
  revert h
  induction t using tree_induction with
  | step b cs ih =>
    intro h
    obtain ⟨hb, u, hc⟩ := (valid_node ..).mp h
    have e := root_step b cs u hc (fun c m => (ih c m (hc c m)).2)
    refine ⟨?_, e⟩
    have w := e.preserve u (fun _ => by omega)
    rw [grow_node] at w ⊢
    rw [valid_node]
    refine ⟨by omega, w, ?_⟩
    intro c m
    rcases List.mem_append.mp m with l | r
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp l
      exact (ih d hd (hc d hd)).1
    · rw [(List.mem_replicate.mp r).2]
      exact leaf_valid _

theorem graph_valid (n : ℕ) : Valid n (caldwellGraph n) := by
  induction n with
  | zero => exact leaf_valid _
  | succ n ih => exact (grow_step n _ ih).1

theorem total_zero (n v r : ℕ) (t : CaldwellPathTree) (h : Valid n t)
    (hr : n < v + r) : total n v t r = 0 := by
  revert h
  induction t using tree_induction with
  | step b cs ih =>
    intro h
    obtain ⟨_, u, hc⟩ := (valid_node ..).mp h
    rw [total_node, add_eq_zero_iff_of_nonneg (Nat.zero_le _) (Nat.zero_le _)]
    constructor
    · split
      · subst b
        exact (u r).2 hr
      · rfl
    · apply List.sum_eq_zero
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact ih d hd (hc d hd)

theorem total_step (n v : ℕ) (t : CaldwellPathTree) (h : Valid n t) :
    Transfer n (total n v t) (total (n + 1) v (caldwellGrow n t)) := by
  revert h
  induction t using tree_induction with
  | step b cs ih =>
    intro h
    have hc := ((valid_node ..).mp h).2.2
    have e : Transfer n (fun r => if b = v then row n (.node b cs) r else 0)
        (fun r => if b = v then row (n + 1) (caldwellGrow n (.node b cs)) r else 0) := by
      by_cases hb : b = v
      · simpa only [hb, ite_true] using (grow_step n _ h).2
      · simpa only [hb, ite_false] using emptyTransfer n
    have k := Transfer.list cs (total n v) (fun c => total (n + 1) v (caldwellGrow n c))
      (fun c m => ih c m (hc c m))
    intro r
    have z : total (n + 1) v (.node (n + 1) []) (r + 1) = 0 := by
      simp [total_node, row, caldwellPaths]
    simp only [grow_node, total_node, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_replicate, List.sum_replicate, z, smul_zero, add_zero]
    simpa only [grow_node] using e.add k r

theorem wishpool_solution : wishpool_target_prop := by
  intro n r v hr hv
  cases r with
  | zero => omega
  | succ r =>
    change (total (n + 1) v (caldwellGrow n (caldwellGraph n)) (r + 1) : ℚ) =
      ∑ i ∈ range (n + 1 - (r + 1) - v + 1),
        (2 / 2 ^ i : ℚ) * total n v (caldwellGraph n) (r + i)
    rw [total_step n v _ (graph_valid n) r]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [mem_range] at hi
    rw [total_zero _ _ _ _ (graph_valid n) (by omega), Nat.cast_zero, mul_zero]
